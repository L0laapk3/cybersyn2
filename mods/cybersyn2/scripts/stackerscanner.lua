--------------------------------------------------------------------------------
-- Depot stacker scanner.
--
-- Scans the world rail network at the rail-segment level in order to classify
-- segments as "depot stackers" or not.
--
-- A *depot station* is the first (non-temporary, non-interrupt) train stop in a
-- Cybersyn train group's schedule. Every other train stop in the world is a
-- *non-depot station*.
--
-- A *depot stacker* segment is one from which a train cannot reach any non-depot
-- station before first reaching (and stopping at) a depot station. In other
-- words: the parking/queueing area in front of a depot.
--
-- The scan works by "tainting" segments backwards (against the direction of
-- train travel) from every non-depot station. Propagation is blocked by depot
-- stations: a train that would stop at a depot can never continue past it.
-- Anything that ends up tainted is therefore reachable to a real station and is
-- NOT a stacker; anything left untainted is a stacker.
--
-- Directionality is critical: trains cannot reverse, even on bidirectional
-- rails. This is handled by `LuaRailEnd`, which binds a rail to a travel
-- direction; `move_to_segment_end`/`move_forward` only ever advance in that
-- bound direction. We keep our traversal ends pointing *upstream* (away from
-- the station), so moving "forward" along them walks the network backwards
-- exactly along the reverse of legal train movement.
--
-- The scan is spread across many ticks. Results from the previous completed
-- scan are kept live for queries while a new scan is in progress, and the query
-- result is an enum reflecting how much confidence we have in the answer.
--------------------------------------------------------------------------------

local class = require("lib.core.class").class
local thread_lib = require("lib.core.thread")
local events = require("lib.core.event")
local strace = require("lib.core.strace")
local cs2 = _G.cs2
local mod_settings = _G.cs2.mod_settings

local add_workload = thread_lib.add_workload

local FRONT = defines.rail_direction.front
local BACK = defines.rail_direction.back
local CONNECTION_DIRECTIONS = {
	defines.rail_connection_direction.straight,
	defines.rail_connection_direction.left,
	defines.rail_connection_direction.right,
}

-- How long (ticks) to wait after the most recent change before starting a
-- rescan, so that bursts of changes (e.g. bot construction) are coalesced.
local DEBOUNCE_TICKS = 60
-- Maximum time (ticks) a requested rescan may be delayed by debouncing, to
-- prevent starvation during continuous construction.
local MAX_WAIT_TICKS = 600
-- How often (ticks) the idle scanner polls for depot-set changes that do not
-- raise events (e.g. a player editing a train schedule).
local IDLE_POLL_TICKS = 300

local EMPTY = setmetatable({}, { __newindex = function() error("readonly") end })

--------------------------------------------------------------------------------
-- Result enum
--------------------------------------------------------------------------------

---Confidence-ranked result of a depot-stacker query, ordered from "definitely
---not a stacker" to "definitely a stacker".
---@enum Cybersyn.StackerStatus
local StackerStatus = {
	-- The in-progress scan has already tainted this segment: highest confidence
	-- that it is NOT a stacker.
	NON_STACKER = "non_stacker",
	-- The previous completed scan considered this segment non-stacker, but the
	-- in-progress scan has not reached it yet.
	PREVIOUSLY_NON_STACKER = "previously_non_stacker",
	-- No information is available (no scan has completed, or the segment is new).
	UNKNOWN = "unknown",
	-- The previous completed scan considered this segment a stacker, but the
	-- in-progress scan has not reached it yet.
	PREVIOUSLY_STACKER = "previously_stacker",
	-- No scan is running and the last completed scan did not taint this segment:
	-- highest confidence that it IS a stacker.
	STACKER = "stacker",
}
cs2.StackerStatus = StackerStatus

--------------------------------------------------------------------------------
-- State type
--------------------------------------------------------------------------------

---@class (exact) Cybersyn.Internal.StackerScannerState
---@field public committed table<UnitNumber, true> Segment keys tainted (non-stacker) by the last completed scan.
---@field public committed_valid boolean `true` once at least one scan has completed.
---@field public building table<UnitNumber, true>? Segment keys tainted by the in-progress scan, or `nil` if no scan is running.
---@field public dirty boolean `true` if a rescan has been requested.
---@field public rescan_after uint? Earliest tick at which a requested rescan may start.
---@field public rescan_deadline uint? Latest tick at which a requested rescan must start.
---@field public last_depot_names table<string, true> Depot station names used by the last completed scan.
---@field public thread_id Id? Id of the scanner thread.
---@field public overlay_enabled boolean? `true` while the live debug overlay is being drawn.

---@return Cybersyn.Internal.StackerScannerState
local function get_state()
	local ss = storage.stacker_scanner
	if not ss then
		ss = {
			committed = {},
			committed_valid = false,
			building = nil,
			dirty = false,
			last_depot_names = {},
			overlay_enabled = false,
		}
		storage.stacker_scanner = ss
	end
	return ss
end

--------------------------------------------------------------------------------
-- Rail helpers
--------------------------------------------------------------------------------

---@param dir defines.rail_direction
---@return defines.rail_direction
local function flip(dir) if dir == FRONT then return BACK else return FRONT end end

---Compute a canonical key for the rail segment a rail belongs to. The key is
---the lower of the unit numbers of the segment's two end rails, which is stable
---for every rail in the segment regardless of orientation.
---@param rail LuaEntity A *valid* rail.
---@return UnitNumber? key `nil` if the segment could not be resolved.
local function segment_key(rail)
	if (not rail) or not rail.valid then return nil end
	local r1 = rail.get_rail_segment_end(FRONT)
	local r2 = rail.get_rail_segment_end(BACK)
	local u1 = r1 and r1.unit_number
	local u2 = r2 and r2.unit_number
	if not u1 then return u2 end
	if not u2 then return u1 end
	if u1 < u2 then return u1 else return u2 end
end
cs2.stacker_segment_key = segment_key

--------------------------------------------------------------------------------
-- Depot detection
--------------------------------------------------------------------------------

---Compute the set of depot station names: the first concrete (non-temporary,
---non-interrupt) station record in each Cybersyn train group's schedule.
---@return table<string, true>
local function compute_depot_names()
	local names = {}
	for _, group in pairs(storage.train_groups or EMPTY) do
		for vehicle_id in pairs(group.trains or EMPTY) do
			local train = storage.vehicles[vehicle_id] --[[@as Cybersyn.Train?]]
			local lua_train = train and train.lua_train
			if lua_train and lua_train.valid then
				local schedule = lua_train.get_schedule()
				if schedule then
					local count = schedule.get_record_count() or 0
					for i = 1, count do
						local rec = schedule.get_record({ schedule_index = i })
						if
							rec
							and rec.station
							and not rec.temporary
							and not rec.created_by_interrupt
						then
							names[rec.station] = true
							break
						end
					end
				end
				-- One representative train per group is sufficient; groups share
				-- a schedule.
				break
			end
		end
	end
	return names
end

---@param a table<string, true>
---@param b table<string, true>
---@return boolean
local function name_sets_equal(a, b)
	for k in pairs(a) do
		if not b[k] then return false end
	end
	for k in pairs(b) do
		if not a[k] then return false end
	end
	return true
end

---@param stop LuaEntity A *valid* train stop.
---@param depot_names table<string, true>
---@return boolean
local function stop_is_depot(stop, depot_names)
	local name = stop.backer_name
	return (name ~= nil) and (depot_names[name] == true)
end

--------------------------------------------------------------------------------
-- Scanner thread
--------------------------------------------------------------------------------

---@class (exact) Cybersyn.StackerScanner: StatefulThread
---@field public state "idle"|"scan_init"|"scan"|"scan_done"
---@field public frontier {rail: LuaEntity, dir: defines.rail_direction}[]? DFS stack of upstream-pointing rail ends to expand.
---@field public depot_names table<string, true>? Depot station names for the current scan.
---@field public scan_started_tick uint? Tick the current scan began (for timing).
local StackerScanner = class("StackerScanner", cs2.StatefulThread)
cs2.StackerScanner = StackerScanner

function StackerScanner:new()
	local thread = cs2.StatefulThread.new(self, "idle") --[[@as Cybersyn.StackerScanner]]
	thread.friendly_name = "stacker_scanner"
	return thread
end

--------------------------------------------------------------------------------
-- Rescan requests
--------------------------------------------------------------------------------

---Request a (debounced) full rescan of the rail network.
local function request_rescan()
	local ss = get_state()
	ss.dirty = true
	local now = game.tick
	if not ss.rescan_deadline then ss.rescan_deadline = now + MAX_WAIT_TICKS end
	local soft = now + DEBOUNCE_TICKS
	ss.rescan_after = (soft < ss.rescan_deadline) and soft or ss.rescan_deadline
	local thread = ss.thread_id and thread_lib.get_thread(ss.thread_id)
	if thread then thread:wake() end
end
cs2.request_stacker_rescan = request_rescan

--------------------------------------------------------------------------------
-- State: idle
--------------------------------------------------------------------------------

function StackerScanner:idle()
	local ss = get_state()
	if ss.dirty then
		local now = game.tick
		local after = ss.rescan_after or now
		if now >= after then
			ss.dirty = false
			ss.rescan_after = nil
			ss.rescan_deadline = nil
			self:set_state("scan_init")
		else
			self:sleep_until(after)
			self:yield()
		end
		return
	end

	-- Poll for depot-set changes that don't raise events (e.g. schedule edits).
	local current = compute_depot_names()
	if not name_sets_equal(current, ss.last_depot_names or EMPTY) then
		request_rescan()
		self:sleep_for(1)
		self:yield()
		return
	end

	self:sleep_for(IDLE_POLL_TICKS)
	self:yield()
end

--------------------------------------------------------------------------------
-- State: scan_init
--------------------------------------------------------------------------------

function StackerScanner:enter_scan_init()
	local ss = get_state()
	self.depot_names = compute_depot_names()
	ss.building = {}
	self.frontier = {}
	self.scan_started_tick = game.tick
	if ss.overlay_enabled then
		game.print("[CS2 stacker] scan started.")
	end
end

function StackerScanner:scan_init()
	local ss = get_state()
	local building = ss.building
	local frontier = self.frontier
	local depot_names = self.depot_names
	if not (building and frontier and depot_names) then
		-- Defensive: state was clobbered; restart.
		self:set_state("idle")
		self:yield()
		return
	end

	-- Seed the taint from every non-depot train stop in the world. A station
	-- sits at one end of its rail segment; the segment is reachable to that
	-- station, so it is tainted, and we begin walking upstream from it.
	local count = 0
	for _, surface in pairs(game.surfaces) do
		local stops = surface.find_entities_filtered({ type = "train-stop" })
		count = count + #stops
		for i = 1, #stops do
			local stop = stops[i]
			if stop.valid and not stop_is_depot(stop, depot_names) then
				local rail = stop.connected_rail
				if rail and rail.valid then
					local key = segment_key(rail)
					if key and not building[key] then
						building[key] = true
						-- Point away from the stop (upstream / where trains
						-- arrive from).
						frontier[#frontier + 1] = {
							rail = rail,
							dir = flip(stop.connected_rail_direction),
						}
					end
				end
			end
		end
	end

	add_workload(self.workload_counter, count)
	self:set_state("scan")
	self:yield()
end

--------------------------------------------------------------------------------
-- State: scan
--------------------------------------------------------------------------------

function StackerScanner:scan()
	local ss = get_state()
	local building = ss.building
	local frontier = self.frontier
	local depot_names = self.depot_names
	if not (building and frontier and depot_names) then
		self:set_state("idle")
		self:yield()
		return
	end

	local budget = mod_settings.stacker_scan_segments_per_tick or 100
	if budget < 1 then budget = 1 end

	local processed = 0
	while processed < budget do
		local n = #frontier
		if n == 0 then
			add_workload(self.workload_counter, processed)
			self:set_state("scan_done")
			return
		end

		-- Depth-first: pop from the end.
		local item = frontier[n]
		frontier[n] = nil
		processed = processed + 1

		local rail = item.rail
		if rail and rail.valid then
			-- Reconstruct an upstream-pointing end and walk to this segment's
			-- upstream boundary.
			local e = rail.get_rail_end(item.dir)
			if e and e.valid then
				e.move_to_segment_end()
				for ci = 1, 3 do
					local e2 = e.make_copy()
					if e2.move_forward(CONNECTION_DIRECTIONS[ci]) then
						local nrail = e2.rail
						if nrail and nrail.valid then
							local zkey = segment_key(nrail)
							if zkey and not building[zkey] then
								-- Barrier: if a depot stops trains at this
								-- predecessor's downstream (forward) end, then a
								-- train here can never reach the station; do not
								-- taint it. The downstream end is opposite the
								-- direction e2 now points.
								local boundary_stop =
									nrail.get_rail_segment_stop(flip(e2.direction))
								local blocked = boundary_stop
									and boundary_stop.valid
									and stop_is_depot(boundary_stop, depot_names)
								if not blocked then
									building[zkey] = true
									frontier[#frontier + 1] =
										{ rail = nrail, dir = e2.direction }
								end
							end
						end
					end
				end
			end
		end
	end

	add_workload(self.workload_counter, processed)
	self:yield()
end

--------------------------------------------------------------------------------
-- State: scan_done
--------------------------------------------------------------------------------

function StackerScanner:scan_done()
	local ss = get_state()
	ss.committed = ss.building or {}
	ss.committed_valid = true
	ss.building = nil
	ss.last_depot_names = self.depot_names or {}
	local tainted = 0
	for _ in pairs(ss.committed) do tainted = tainted + 1 end
	self.frontier = nil
	self.depot_names = nil
	strace.trace("stacker_scanner: scan complete")
	if ss.overlay_enabled then
		local elapsed = self.scan_started_tick and (game.tick - self.scan_started_tick) or 0
		game.print(
			"[CS2 stacker] scan finished in "
				.. elapsed
				.. " ticks ("
				.. tainted
				.. " non-stacker segments)."
		)
	end
	self.scan_started_tick = nil
	self:set_state("idle")
	self:yield()
end

--------------------------------------------------------------------------------
-- Queries
--------------------------------------------------------------------------------

---@param key UnitNumber?
---@return Cybersyn.StackerStatus
local function classify(key)
	if not key then return StackerStatus.UNKNOWN end
	local ss = get_state()
	if ss.building then
		-- A scan is in progress.
		if ss.building[key] then return StackerStatus.NON_STACKER end
		if ss.committed_valid then
			if ss.committed[key] then
				return StackerStatus.PREVIOUSLY_NON_STACKER
			else
				return StackerStatus.PREVIOUSLY_STACKER
			end
		end
		return StackerStatus.UNKNOWN
	else
		-- No scan running; the committed result is authoritative.
		if ss.committed_valid then
			if ss.committed[key] then
				return StackerStatus.NON_STACKER
			else
				return StackerStatus.STACKER
			end
		end
		return StackerStatus.UNKNOWN
	end
end

---Determine whether the rail segment a given rail belongs to is a depot stacker.
---@param rail LuaEntity? A rail entity.
---@return Cybersyn.StackerStatus
function cs2.get_rail_stacker_status(rail)
	if (not rail) or not rail.valid then return StackerStatus.UNKNOWN end
	return classify(segment_key(rail))
end

---Determine whether a train is currently in a depot stacker section.
---@param train Cybersyn.Train? A Cybersyn train.
---@return Cybersyn.StackerStatus
function cs2.is_train_in_depot_stacker(train)
	if not train then return StackerStatus.UNKNOWN end
	local lua_train = train.lua_train
	if (not lua_train) or not lua_train.valid then return StackerStatus.UNKNOWN end

	local rail
	local fe = lua_train.front_end
	if fe and fe.valid and fe.rail and fe.rail.valid then
		rail = fe.rail
	else
		local be = lua_train.back_end
		if be and be.valid and be.rail and be.rail.valid then rail = be.rail end
	end
	if not rail then return StackerStatus.UNKNOWN end
	return classify(segment_key(rail))
end

--------------------------------------------------------------------------------
-- Debug helpers
--------------------------------------------------------------------------------

local RAIL_TYPES = {
	"straight-rail",
	"curved-rail-a",
	"curved-rail-b",
	"half-diagonal-rail",
}

-- Five-step gradient from "definitely a stacker" (red) to "definitely not a
-- stacker" (dark green), with the two "outdated" states and "unknown" between.
local STATUS_COLORS = {
	[StackerStatus.STACKER] = { r = 1, g = 0, b = 0 }, -- red
	[StackerStatus.PREVIOUSLY_STACKER] = { r = 1, g = 0.5, b = 0 }, -- orange
	[StackerStatus.UNKNOWN] = { r = 1, g = 1, b = 0 }, -- yellow
	[StackerStatus.PREVIOUSLY_NON_STACKER] = { r = 0.5, g = 1, b = 0 }, -- lime
	[StackerStatus.NON_STACKER] = { r = 0, g = 0.5, b = 0 }, -- dark green
}

-- All connection slots a rail can have, so the overlay can follow the track
-- through curves and junctions regardless of rail geometry.
local RAIL_DIRECTIONS = { FRONT, BACK }

-- How often (ticks) the live overlay is redrawn while enabled.
local OVERLAY_REDRAW_TICKS = 15
-- Lifetime of each drawn line. Kept longer than the redraw interval so the
-- overlay stays continuous (with brief overlap) even if a redraw is delayed.
local OVERLAY_TTL = OVERLAY_REDRAW_TICKS * 2 + 6

local OVERLAY_LINE_WIDTH = 5

---Draw one frame of the live stacker overlay across every surface. Each rail is
---linked to its connected neighbours by a colored line, so the lines lie along
---the track. Lines are short-lived and continuously redrawn, so no render
---objects need to be tracked or destroyed.
local function draw_overlay_frame()
	for _, surface in pairs(game.surfaces) do
		local rails = surface.find_entities_filtered({ type = RAIL_TYPES })
		local status_cache = {}
		for i = 1, #rails do
			local rail = rails[i]
			if rail.valid then
				local key = segment_key(rail)
				local status = key and status_cache[key]
				if status == nil then
					status = classify(key)
					if key then status_cache[key] = status end
				end
				local color = STATUS_COLORS[status]
					or STATUS_COLORS[StackerStatus.UNKNOWN]
				local from = rail.position
				local un = rail.unit_number
				for d = 1, #RAIL_DIRECTIONS do
					for c = 1, #CONNECTION_DIRECTIONS do
						local nb = rail.get_connected_rail({
							rail_direction = RAIL_DIRECTIONS[d],
							rail_connection_direction = CONNECTION_DIRECTIONS[c],
						})
						-- Draw each edge once (the lower-unit-number rail owns it).
						if nb and nb.valid and (not un or nb.unit_number > un) then
							rendering.draw_line({
								color = color,
								width = OVERLAY_LINE_WIDTH,
								from = from,
								to = nb.position,
								surface = surface,
								draw_on_ground = true,
								time_to_live = OVERLAY_TTL,
							})
						end
					end
				end
			end
		end
	end
end

---Enable or disable the live debug overlay.
---@param enabled boolean
function cs2.debug.set_stacker_overlay(enabled)
	local ss = get_state()
	ss.overlay_enabled = enabled and true or false
	if ss.overlay_enabled then
		-- Draw an immediate first frame so there is no startup delay.
		draw_overlay_frame()
	end
end

---@return boolean
function cs2.debug.get_stacker_overlay() return get_state().overlay_enabled == true end

---Print the current scanner state and the status of the rail nearest a player.
---@param player_index PlayerIndex
function cs2.debug.print_stacker_status(player_index)
	local player = game.get_player(player_index)
	if not player then return end
	local ss = get_state()

	local names = {}
	for n in pairs(compute_depot_names()) do
		names[#names + 1] = n
	end
	player.print(
		"[CS2 stacker] depot stations: "
			.. (next(names) and table.concat(names, ", ") or "(none)")
	)
	player.print(
		"[CS2 stacker] scanning="
			.. tostring(ss.building ~= nil)
			.. " committed_valid="
			.. tostring(ss.committed_valid)
	)

	local rails = player.surface.find_entities_filtered({
		type = RAIL_TYPES,
		position = player.position,
		radius = 8,
	})
	local nearest, nearest_d
	local px, py = player.position.x, player.position.y
	for _, r in pairs(rails) do
		local dx, dy = r.position.x - px, r.position.y - py
		local d = dx * dx + dy * dy
		if (not nearest_d) or d < nearest_d then
			nearest_d = d
			nearest = r
		end
	end
	if nearest then
		player.print(
			"[CS2 stacker] nearest rail segment status: "
				.. classify(segment_key(nearest))
		)
	else
		player.print("[CS2 stacker] no rail within 8 tiles of player")
	end
end

---Force an immediate rescan, bypassing the debounce delay.
function cs2.force_stacker_rescan()
	local ss = get_state()
	ss.dirty = true
	ss.rescan_after = game.tick
	ss.rescan_deadline = game.tick
	local thread = ss.thread_id and thread_lib.get_thread(ss.thread_id)
	if thread then thread:wake() end
end

--------------------------------------------------------------------------------
-- Lifecycle & triggers
--------------------------------------------------------------------------------

local function ensure_thread()
	local ss = get_state()
	local existing = ss.thread_id and thread_lib.get_thread(ss.thread_id)
	if existing then return existing end
	local thread = StackerScanner:new()
	ss.thread_id = thread.id
	thread:wake()
	return thread
end

events.bind("on_startup", function()
	local ss = get_state()
	ss.committed = ss.committed or {}
	ss.committed_valid = false
	ss.building = nil
	ensure_thread()
	request_rescan()
end)

-- Safety net: `on_startup` is only raised on `on_init` and `/cs2-restart`, not
-- when an existing save is loaded with updated mod files. To guarantee the
-- singleton scanner thread exists regardless of how the mod was loaded, check
-- for it periodically and bootstrap it (plus request an initial scan) if it is
-- missing. Once the thread exists this is a cheap no-op table lookup.
events.bind(events.nth_tick(60), function()
	local ss = get_state()
	local thread = ss.thread_id and thread_lib.get_thread(ss.thread_id)
	if not thread then
		ensure_thread()
		request_rescan()
	end
end)

-- Deleting a rail can disconnect the network, so previously non-stacker
-- segments may become stackers: a full rescan is required.
cs2.on_broken_rail(function() request_rescan() end)

-- Building a rail can only add connectivity. A full rescan is still correct
-- (and debounced to coalesce construction bursts); an incremental update would
-- be a valid future optimization.
cs2.on_built_rail(function() request_rescan() end)

-- Depot set may change when train groups appear/disappear.
events.bind("cs2.group_created", function() request_rescan() end)
events.bind("cs2.group_destroyed", function() request_rescan() end)

-- The mod list changing can alter rail/stop prototypes; rescan from scratch.
-- Also (re)create the thread here: a config change is the normal path for a mod
-- update on an existing save, and `on_startup` is not raised in that case.
events.bind("on_configuration_changed", function()
	ensure_thread()
	request_rescan()
end)

-- Surfaces being created/cleared/deleted changes the rail network.
cs2.on_surface(function() request_rescan() end)

-- Live debug overlay: redraw periodically while enabled so it reflects scan
-- progress in real time.
events.bind(events.nth_tick(OVERLAY_REDRAW_TICKS), function()
	if get_state().overlay_enabled then draw_overlay_frame() end
end)
