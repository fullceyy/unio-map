"""Turn the raw OpenStreetMap snapshots into web/data.json for the map.

Inputs (from scripts/fetch_osm.py):
    data/raw/osm.json.gz      campus surroundings: streets, buildings, green areas, shops, banks
    data/raw/transit.json.gz  stations, bus routes stopping at campus, streets towards the stations

Run from the project root:  python scripts/process.py
All settings are in the block below.
"""
import collections
import gzip
import heapq
import json
import math
import os
from pathlib import Path

import numpy as np
import shapely
from shapely.geometry import LineString, Point, Polygon, mapping
from shapely.ops import substring, unary_union

# =============================================================================
# Settings
# =============================================================================

ROOT = Path(__file__).resolve().parent.parent
RAW_PATHS = [ROOT / 'data' / 'raw' / 'osm.json.gz', ROOT / 'data' / 'raw' / 'transit.json.gz']
OUT_PATH = ROOT / 'web' / 'data.json'

LAT0, LON0 = 50.87978, 20.63959   # map centre (the campus)
SPEED = 80.0                      # walking speed in m/min (4.8 km/h)
MAX_MINUTES = 15.0                # places further than this walk are left out (stations excepted)...
NO_WALK_LIMIT = {'grocery'}       # ...except these, which are listed anywhere on the map
R_MAP = 2900                      # basemap radius in metres (reaches the stations and the outer supermarkets)
LABEL_RADIUS = 2700               # street names further than this are not labelled

# Campus enclosure: the OSM university area plus extra buildings joined to it.
CAMPUS_WAY_ID = 448310529         # amenity=university "Politechnika Świętokrzyska"
CAMPUS_EXTRA_WAY_IDS = [
    138124723,  # main building incl. the CENWIS wing (one OSM way)
    193370048,  # university building north of Studencka (east)
    193370138,  # university building at Studencka 1
]
UJK_STREETS = ('Aleja IX Wieków Kielc',)  # university buildings here belong to UJK, not PŚk

# Several OSM buildings that form one site: same name/address on the map, coloured and selected
# together. The first way is the main building.
BUILDING_GROUPS = [
    {'name': 'Centrum Laserowych Technologii Metali',
     'address': 'Aleja Tysiąclecia Państwa Polskiego 23',
     'ways': [421771902, 421770785, 263214286]},
    {'name': 'Kielce Główne railway station',
     'ways': [132479543, 242747505, 242748379]},  # station hall + the two platform roofs
]

# Supermarkets: only these big chains (matched against the OSM brand or name, case-insensitive).
GROCERY_CHAINS = ('Biedronka', 'Lidl', 'Aldi', 'Kaufland', 'Auchan', 'Netto', 'Dino', 'Stokrotka',
                  'Intermarché', 'Polomarket', 'Carrefour')
# Places left off the map: closed but still in OpenStreetMap, or not wanted. Matched by name,
# ignoring case and quotation marks. For closed places, also fix them on openstreetmap.org.
HIDDEN_PLACE_NAMES = {'Carrefour', 'TK Maxx', 'Pawilony przy Wiśniowej', 'Centrum Rondo'}
# Single places to leave off the map, by OSM id ("n" = node, "w" = way), e.g. one closed branch of a
# bank whose other branches should stay. Open the site with #debug at the end of the address to see
# each place's id in its card.
HIDDEN_PLACE_IDS = {
    'n1909903883',  # ING Bank Śląski, Rynek 1 – closed
    'n4232364643',  # PKO BP – closed
}
# Label shown under a place's name, by its OSM shop/amenity value.
KIND_LABELS = {'supermarket': 'Supermarket', 'mall': 'Shopping mall',
               'department_store': 'Department store', 'bank': 'Bank'}

# "Getting here": where newcomers arrive, and the bus stop at campus they should get off at.
ORIGINS = [
    {'id': 'train', 'name': 'Kielce Główne railway station', 'short': 'Railway station',
     'osm': ('node', 1953748941), 'stop_radius': 450,
     'building_way': 132479543},  # the station point lies just outside its building in OSM
    {'id': 'bus', 'name': 'Kielce bus station (Dworzec Autobusowy)', 'short': 'Bus station',
     'osm': ('way', 132479551), 'stop_radius': 350},
]
CAMPUS_STOP_NAME = 'Politechnika'

# Roads: OSM highway value -> class drawn by the page. Ways in NO_WALK are not used for walking.
ROAD_CLASSES = {
    **dict.fromkeys(['primary', 'primary_link', 'secondary', 'secondary_link', 'tertiary',
                     'tertiary_link', 'motorway', 'motorway_link', 'trunk'], 'major'),
    **dict.fromkeys(['residential', 'living_street', 'unclassified', 'road'], 'minor'),
    'service': 'service',
    **dict.fromkeys(['footway', 'path', 'cycleway', 'pedestrian', 'steps', 'track', 'bridleway'], 'path'),
}
NO_WALK = {'motorway', 'motorway_link', 'trunk', 'trunk_link', 'construction', 'proposed',
           'platform', 'bus_stop', 'raceway'}

# =============================================================================
# Helpers: local metric coordinates around the campus
# =============================================================================

KX = math.cos(math.radians(LAT0)) * 111320.0  # metres per degree of longitude here
KY = 110540.0                                 # metres per degree of latitude


def xy(lon, lat):
    return ((lon - LON0) * KX, (lat - LAT0) * KY)


def ll(x, y):
    return (round(LON0 + x / KX, 6), round(LAT0 + y / KY, 6))


def geom_ll(geom):
    """Shapely geometry in metres -> GeoJSON geometry in lon/lat (5 decimals, about 1 m)."""
    def rnd(c):
        if isinstance(c[0], (int, float)): return [round(c[0], 5), round(c[1], 5)]
        return [rnd(v) for v in c]
    lonlat = shapely.transform(geom, lambda a: np.column_stack((LON0 + a[:, 0] / KX, LAT0 + a[:, 1] / KY)))
    m = mapping(lonlat)
    return {'type': m['type'], 'coordinates': rnd(m['coordinates'])}


def way_points(e):
    return [xy(p['lon'], p['lat']) for p in e['geometry']]


def element_lonlat(e):
    c = e.get('center') or e
    return (c['lon'], c['lat'])


def add_address(place, tags):
    if tags.get('addr:street'): place['s'] = tags['addr:street']
    if tags.get('addr:housenumber'): place['hn'] = tags['addr:housenumber']


def is_hidden(name):
    clean = lambda n: n.strip('„”“"\' ').lower()
    return clean(name) in {clean(n) for n in HIDDEN_PLACE_NAMES}


def is_student_dorm(tags):
    """A PŚk student dorm (UJK, the other university in Kielce, names its dorms the same way)."""
    name = tags.get('name', '')
    return tags.get('building') == 'dormitory' and name.startswith('Dom Studenta') and 'UJK' not in name


feature_collection = lambda features: {'type': 'FeatureCollection', 'features': features}

# =============================================================================
# Load: merge both snapshots (the same element can appear in both, or twice in one)
# =============================================================================

merged = {}
for path in RAW_PATHS:
    with gzip.open(path, 'rt', encoding='utf-8') as f:
        for e in json.load(f)['elements']:
            merged.setdefault((e['type'], e['id']), {}).update(e)
ELS = list(merged.values())
by_id = lambda kind, osm_id: merged[(kind, osm_id)]

# =============================================================================
# Campus enclosure
# =============================================================================

campus = Polygon(way_points(by_id('way', CAMPUS_WAY_ID))).buffer(0)
extra = [Polygon(way_points(by_id('way', w))).buffer(0) for w in CAMPUS_EXTRA_WAY_IDS if ('way', w) in merged]
if extra:
    # join the extra buildings to the campus; the +/-15 m buffer bridges the gaps between them
    campus = unary_union([campus] + [g.buffer(3) for g in extra]).buffer(15).buffer(-15)
print('campus area m2', round(campus.area))

# =============================================================================
# Roads (basemap) and the walking graph
# =============================================================================

roads = []
street_lines = collections.defaultdict(list)  # street name -> its pieces, for labels
adj = collections.defaultdict(list)           # node id -> [(neighbour, metres)]
node_xy = {}

for e in ELS:
    t = e.get('tags', {})
    if e['type'] != 'way' or 'highway' not in t or 'geometry' not in e: continue
    hw = t['highway']
    pts = way_points(e)

    road_class = ROAD_CLASSES.get(hw)
    if road_class and len(pts) > 1 and t.get('area') != 'yes':
        line = LineString(pts)
        if line.distance(Point(0, 0)) < R_MAP:
            roads.append({'type': 'Feature', 'properties': {'c': road_class}, 'geometry': geom_ll(line.simplify(1.0))})
            if t.get('name') and road_class in ('major', 'minor'):
                street_lines[t['name']].append(line)

    if hw in NO_WALK or t.get('foot') == 'no': continue
    if t.get('access') in ('private', 'no') and t.get('foot') not in ('yes', 'designated', 'permissive'): continue
    nodes = e.get('nodes')
    if not nodes or len(nodes) != len(pts): continue
    cost = 1.3 if hw == 'steps' else 1.0
    for node, p in zip(nodes, pts): node_xy[node] = p
    for a, b in zip(nodes, nodes[1:]):
        w = math.dist(node_xy[a], node_xy[b]) * cost
        adj[a].append((b, w)); adj[b].append((a, w))
print('graph nodes', len(node_xy))

# Multi-source Dijkstra: every path node on campus starts at distance 0.
campus_edge = campus.buffer(3)
sources = [n for n, p in node_xy.items() if campus_edge.contains(Point(p))]
dist = {n: 0.0 for n in sources}
queue = [(0.0, n) for n in sources]
heapq.heapify(queue)
LIMIT = 60 * SPEED  # far enough to reach everything on the map
while queue:
    d, u = heapq.heappop(queue)
    if d > dist[u] or d > LIMIT: continue
    for v, w in adj[u]:
        if d + w < dist.get(v, math.inf):
            dist[v] = d + w
            heapq.heappush(queue, (d + w, v))
print('sources', len(sources), 'reached', len(dist))

# Grid index of reached nodes, to snap a place to the nearest path.
CELL = 50
grid = collections.defaultdict(list)
for n in dist:
    x, y = node_xy[n]
    grid[(int(x // CELL), int(y // CELL))].append(n)


def snap(x, y):
    """Nearest reached path node to (x, y) within ~150 m, and the distance to it."""
    best, best_d = None, math.inf
    cx, cy = int(x // CELL), int(y // CELL)
    for r in range(4):
        for i in range(cx - r, cx + r + 1):
            for j in range(cy - r, cy + r + 1):
                if max(abs(i - cx), abs(j - cy)) != r: continue
                for n in grid.get((i, j), ()):
                    d = math.dist(node_xy[n], (x, y))
                    if d < best_d: best, best_d = n, d
        if best is not None and best_d < r * CELL: break
    return best, best_d


def walk_from_campus(x, y):
    """Walking distance in metres from the campus edge to (x, y), or None if off the network."""
    n, off_path = snap(x, y)
    return None if n is None else dist[n] + off_path

# =============================================================================
# Buildings (parsed before the places so each place can be matched to its building)
# =============================================================================

buildings = []  # dicts: id, osm, poly, tags, props (props go to data.json)
for e in ELS:
    t = e.get('tags', {})
    if e['type'] != 'way' or 'geometry' not in e or 'building' not in t: continue
    pts = way_points(e)
    if len(pts) < 4: continue
    poly = Polygon(pts).buffer(0)
    if poly.is_empty or poly.area < 12: continue
    levels = t.get('building:levels')
    try: height = float(t['height']) if t.get('height') else (float(levels) * 3.2 if levels else 7.0)
    except ValueError: height = 7.0

    # Campus colour: inside the enclosure, a student dorm, or a PŚk university building nearby.
    is_uni = t.get('amenity') == 'university' or t.get('building') == 'university'
    on_campus = (campus.buffer(5).contains(poly.representative_point()) or is_student_dorm(t)
                 or (is_uni and poly.distance(campus) < 600 and 'Collegium' not in t.get('name', '')
                     and t.get('addr:street') not in UJK_STREETS))

    bid = len(buildings)
    props = {'id': bid, 'h': round(min(height, 120), 1), 'oc': on_campus}
    if on_campus:
        address = ' '.join(x for x in (t.get('addr:street'), t.get('addr:housenumber')) if x)
        if t.get('name'): props['n'] = t['name']
        if address: props['a'] = address
    for gi, group in enumerate(BUILDING_GROUPS):
        if e['id'] in group['ways']:
            props.update({'g': gi, 'n': group['name']})
            if group.get('address'): props['a'] = group['address']
    buildings.append({'id': bid, 'osm': e['id'], 'poly': poly, 'tags': t, 'props': props})

building_tree = shapely.STRtree([b['poly'] for b in buildings])
print('buildings', len(buildings), 'on campus', sum(b['props']['oc'] for b in buildings))


def building_at(x, y):
    """Id of the building whose footprint contains the point (the smallest if several), or None."""
    hits = building_tree.query(Point(x, y), predicate='within')
    if len(hits) == 0: return None
    return min((buildings[i] for i in hits), key=lambda b: b['poly'].area)['id']

# =============================================================================
# Places: supermarkets, malls, banks, student dorms, stations
# =============================================================================

def category(t):
    shop, amenity = t.get('shop'), t.get('amenity')
    if shop in ('mall', 'department_store'): return 'mall'
    if shop == 'supermarket':
        label = f"{t.get('brand', '')} {t.get('name', '')}".lower()
        return 'grocery' if any(chain.lower() in label for chain in GROCERY_CHAINS) else None
    if amenity == 'bank': return 'bank'
    return None


def place(osm, name, kind, cat, lonlat, walk, on_campus=False, building=None, tags=None):
    p = {'id': osm, 'n': name, 'k': kind, 'c': cat, 'm': round(walk / SPEED, 1), 'd': round(walk),
         'ln': round(lonlat[0], 6), 'lt': round(lonlat[1], 6), 'oc': on_campus}
    if tags:
        if tags.get('opening_hours'): p['h'] = tags['opening_hours']
        add_address(p, tags)
    if building is not None: p['b'] = building
    return p


places = []

# Shops, malls and banks
for e in ELS:
    t = e.get('tags', {})
    cat = category(t)
    if not cat or (e['type'] != 'node' and 'center' not in e): continue
    if f"{e['type'][0]}{e['id']}" in HIDDEN_PLACE_IDS: continue
    name = t.get('name') or t.get('brand') or t.get('operator')
    if not name or is_hidden(name): continue
    lonlat = element_lonlat(e)
    x, y = xy(*lonlat)
    inside = campus.contains(Point(x, y))
    walk = 0.0 if inside else walk_from_campus(x, y)
    if walk is None: continue
    if cat not in NO_WALK_LIMIT and walk / SPEED > MAX_MINUTES: continue
    if math.hypot(x, y) > R_MAP: continue
    kind_key = t.get('shop') or t.get('amenity')
    places.append(place(f"{e['type'][0]}{e['id']}", name, KIND_LABELS.get(kind_key, kind_key.capitalize()),
                        cat, lonlat, walk, inside, building_at(x, y), t))

# Student dorms: whole buildings tagged building=dormitory
for b in buildings:
    if not is_student_dorm(b['tags']): continue
    c = b['poly'].representative_point()
    walk = walk_from_campus(c.x, c.y)
    if walk is None or walk / SPEED > MAX_MINUTES: continue
    places.append(place(f"w{b['osm']}", b['tags']['name'], 'Student dorm', 'dorm', ll(c.x, c.y), walk,
                        building=b['id'], tags={k: v for k, v in b['tags'].items() if k.startswith('addr:')}))

# Stations: always listed, whatever the walking time
for o in ORIGINS:
    e = by_id(*o['osm'])
    lonlat = element_lonlat(e)
    x, y = xy(*lonlat)
    building = building_at(x, y)
    if building is None and o.get('building_way'):
        building = next((b['id'] for b in buildings if b['osm'] == o['building_way']), None)
    places.append(place(f"{e['type'][0]}{e['id']}", o['name'], 'Station', 'station', lonlat,
                        walk_from_campus(x, y) or 0, building=building,
                        tags={k: v for k, v in e.get('tags', {}).items() if k.startswith('addr:')}))

# Nearest first; drop duplicates (same name and category within 200 m, e.g. a mall mapped twice)
places.sort(key=lambda p: p['m'])
kept = []
for p in places:
    if not any(q['c'] == p['c'] and q['n'] == p['n'] and abs(q['ln'] - p['ln']) * KX < 200
               and abs(q['lt'] - p['lt']) * KY < 200 for q in kept):
        kept.append(p)
places = kept
print('places', len(places), collections.Counter(p['c'] for p in places))

# =============================================================================
# Basemap: green areas, water, rail, street labels
# =============================================================================

green, water, rail = [], [], []
for e in ELS:
    t = e.get('tags', {})
    if e['type'] != 'way' or 'geometry' not in e or 'building' in t: continue
    pts = way_points(e)
    if t.get('railway') == 'rail' and len(pts) > 1:
        rail.append({'type': 'Feature', 'properties': {}, 'geometry': geom_ll(LineString(pts).simplify(1))})
    elif len(pts) >= 4 and t.get('natural') == 'water':
        water.append({'type': 'Feature', 'properties': {}, 'geometry': geom_ll(Polygon(pts).buffer(0).simplify(1))})
    elif len(pts) >= 4 and (t.get('leisure') or t.get('landuse') or t.get('natural')):
        poly = Polygon(pts).buffer(0)
        if poly.area < 150 or poly.distance(Point(0, 0)) > R_MAP: continue
        kind = ('wood' if t.get('natural') in ('wood', 'scrub') or t.get('landuse') == 'forest'
                else 'pitch' if t.get('leisure') in ('pitch', 'stadium', 'sports_centre') else 'grass')
        green.append({'type': 'Feature', 'properties': {'k': kind}, 'geometry': geom_ll(poly.simplify(1))})

# One label per named street, at the middle of its longest piece, rotated along it
labels = []
for name, lines in street_lines.items():
    line = max(lines, key=lambda g: g.length)
    if line.length < 120: continue
    mid = line.interpolate(0.5, normalized=True)
    if math.hypot(mid.x, mid.y) > LABEL_RADIUS: continue
    a, b = line.interpolate(0.45, normalized=True), line.interpolate(0.55, normalized=True)
    angle = math.degrees(math.atan2(b.y - a.y, b.x - a.x))
    angle = angle - 180 if angle > 90 else angle + 180 if angle < -90 else angle  # keep text upright
    lon, lat = ll(mid.x, mid.y)
    labels.append({'n': name, 'ln': lon, 'lt': lat, 'a': round(-angle)})
print('labels', len(labels), 'green', len(green))

# =============================================================================
# Getting here: direct bus lines from each station to the campus stop
# =============================================================================

stop_names = {e['id']: e['tags'].get('name') for e in ELS if e['type'] == 'node' and e.get('tags')}


def route_line(rel):
    """Chain the relation's ways into one line (in metres), flipping ways where needed."""
    ways = [way_points(m) for m in rel['members']
            if m['type'] == 'way' and m.get('role', '') in ('', 'forward', 'backward') and m.get('geometry')]
    if not ways: return None
    close = lambda a, b: math.dist(a, b) < 1
    line = list(ways[0])
    if len(ways) > 1 and not (close(line[-1], ways[1][0]) or close(line[-1], ways[1][-1])):
        line.reverse()
    for w in ways[1:]:
        if close(line[-1], w[0]): line += w[1:]
        elif close(line[-1], w[-1]): line += w[::-1][1:]
        else: line += w  # gap in the OSM data: just continue
    return LineString(line)


def route_stops(rel):
    """Stops of a route in order, one entry per stop name (stop position and platform merged)."""
    out = []
    for m in rel['members']:
        if m['type'] != 'node' or not m.get('role', '').startswith(('stop', 'platform')): continue
        name = stop_names.get(m['ref'])
        if not name or 'lat' not in m: continue
        pt = xy(m['lon'], m['lat'])
        if out and out[-1]['name'] == name:
            if m['role'].startswith('stop'): out[-1]['xy'] = pt  # prefer the stop position on the road
            continue
        out.append({'name': name, 'xy': pt})
    return out


bus_routes = [e for e in ELS if e['type'] == 'relation' and e.get('tags', {}).get('route') == 'bus']
getting_here = []
for o in ORIGINS:
    origin_lonlat = element_lonlat(by_id(*o['osm']))
    origin = xy(*origin_lonlat)
    best = {}                                     # line ref -> best option
    termini = collections.defaultdict(list)       # (line, boarding stop) -> every terminus seen
    for rel in bus_routes:
        stops = route_stops(rel)
        line = route_line(rel)
        ref = rel['tags'].get('ref', '?')
        for i, board in enumerate(stops):
            walk_to = math.dist(board['xy'], origin)
            if walk_to > o['stop_radius']: continue
            j = next((k for k in range(i + 1, len(stops)) if stops[k]['name'] == CAMPUS_STOP_NAME), None)
            if j is None or line is None: continue
            alight = stops[j]
            start, end = line.project(Point(board['xy'])), line.project(Point(alight['xy']))
            if end <= start: continue
            ride = substring(line, start, end).simplify(2)
            if ride.length > 2.5 * math.dist(board['xy'], alight['xy']): continue  # loop route detour
            opt = {'line': ref, 'night': ref.upper().startswith('N'),
                   'towards': rel['tags'].get('to') or stops[-1]['name'],
                   'board': board['name'], 'boardLL': list(ll(*board['xy'])),
                   'alight': alight['name'], 'alightLL': list(ll(*alight['xy'])),
                   'stops': j - i, 'walkTo': round(walk_to),
                   'walkFrom': round(Point(alight['xy']).distance(campus)),
                   'path': [list(ll(x, y)) for x, y in ride.coords], 'rideMeters': round(ride.length)}
            if opt['towards'] not in termini[(ref, opt['board'])]:
                termini[(ref, opt['board'])].append(opt['towards'])
            # per line: the closest boarding stop, then the fewest stops
            if ref not in best or (opt['walkTo'], opt['stops']) < (best[ref]['walkTo'], best[ref]['stops']):
                best[ref] = opt
    for q in best.values():  # a line can end at different termini depending on the trip
        q['towards'] = ' / '.join(termini[(q['line'], q['board'])])
    options = sorted(best.values(), key=lambda q: (q['night'], q['walkTo'] > 200, q['stops']))
    getting_here.append({'id': o['id'], 'name': o['name'], 'short': o['short'],
                         'll': [round(c, 6) for c in origin_lonlat], 'options': options})
    print('getting here from', o['id'], [(q['line'], q['board'], q['stops']) for q in options])

# =============================================================================
# Write web/data.json
# =============================================================================

out = {
    'center': [LON0, LAT0],
    'campus': {'type': 'Feature', 'properties': {}, 'geometry': geom_ll(campus)},
    'roads': feature_collection(roads),
    'buildings': feature_collection([{'type': 'Feature', 'properties': b['props'],
                                      'geometry': geom_ll(b['poly'].simplify(0.5))} for b in buildings]),
    'green': feature_collection(green),
    'water': feature_collection(water),
    'rail': feature_collection(rail),
    'labels': labels,
    'pois': places,
    'gettingHere': getting_here,
}
with open(OUT_PATH, 'w', encoding='utf-8') as f:
    json.dump(out, f, ensure_ascii=False, separators=(',', ':'))
print('wrote', OUT_PATH, os.path.getsize(OUT_PATH) // 1024, 'KB')
