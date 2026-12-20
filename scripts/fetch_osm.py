"""Download fresh OpenStreetMap data around the campus from the Overpass API.

Run from the project root:  python scripts/fetch_osm.py
Writes data/raw/osm.json.gz (campus surroundings) and data/raw/transit.json.gz (stations,
bus routes, streets towards the stations). Then run scripts/process.py to rebuild web/data.json.

Only uses the Python standard library. Public Overpass servers are often busy,
so this tries several mirrors and retries with back-off.
"""
import gzip, json, sys, time, urllib.parse, urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'data' / 'raw' / 'osm.json.gz'
OUT_TRANSIT = ROOT / 'data' / 'raw' / 'transit.json.gz'

LAT, LON = 50.87978, 20.63959      # centre of the PŚk campus
CAMPUS_WAY_ID = 448310529          # amenity=university polygon
R_ALL = 3000                       # metres: streets, green areas, amenities (a bit past the map's edge)
R_BLD = 3000                       # metres: buildings

C, B = f'{R_ALL},{LAT},{LON}', f'{R_BLD},{LAT},{LON}'
QUERY = f"""[out:json][timeout:150];
way({CAMPUS_WAY_ID});out body geom;
way(around:{C})["highway"];out body geom;
way(around:{B})["building"];out tags geom;
(way(around:{C})["leisure"~"^(park|garden|pitch|playground|sports_centre|stadium)$"];
 way(around:{C})["landuse"~"^(grass|forest|recreation_ground|meadow|cemetery|village_green)$"];
 way(around:{C})["natural"~"^(water|wood|scrub)$"];
 way(around:{C})["railway"="rail"];);out tags geom;
(nwr(around:{C})["shop"~"^(supermarket|mall|department_store)$"];
 nwr(around:{C})["amenity"="bank"];);out center tags;"""

# Stations, every bus route stopping near campus (with its stops), and the area towards the stations.
BB = '50.862,20.600,50.888,20.634'
STOPS_NEAR_CAMPUS = f'node(around:450,{LAT},{LON})["highway"="bus_stop"]'
TRANSIT_QUERY = f"""[out:json][timeout:170];
(nwr["railway"="station"](50.85,20.58,50.91,20.69);nwr["amenity"="bus_station"](50.85,20.58,50.91,20.69);
 nwr["public_transport"="station"](50.85,20.58,50.91,20.69););
out center tags;
{STOPS_NEAR_CAMPUS}->.ps;
rel(bn.ps)["route"="bus"]->.rr;
.rr out body geom;
(node(r.rr:"stop");node(r.rr:"platform");node(r.rr:"stop_entry_only");node(r.rr:"stop_exit_only");
 node(r.rr:"platform_entry_only");node(r.rr:"platform_exit_only"););
out tags;
way["highway"]({BB});out body geom;
way["building"]({BB});out tags geom;
(way["leisure"~"^(park|garden|pitch|playground|sports_centre|stadium)$"]({BB});
 way["landuse"~"^(grass|forest|recreation_ground|meadow|cemetery|village_green|railway)$"]({BB});
 way["natural"~"^(water|wood|scrub)$"]({BB});way["railway"~"^(rail|platform)$"]({BB}););out tags geom;"""

MIRRORS = [
    'https://overpass-api.de/api/interpreter',
    'https://overpass.private.coffee/api/interpreter',
    'https://maps.mail.ru/osm/tools/overpass/api/interpreter',
]


def fetch(query):
    body = urllib.parse.urlencode({'data': query}).encode()
    for attempt in range(6):
        url = MIRRORS[attempt % len(MIRRORS)]
        print(f'[{attempt + 1}] {url} ...', flush=True)
        try:
            req = urllib.request.Request(url, data=body, headers={'User-Agent': 'psk-campus-map/1.0'})
            with urllib.request.urlopen(req, timeout=200) as r:
                text = r.read().decode('utf-8')
            data = json.loads(text)
            if data.get('remark'):  # e.g. a timeout: the answer is incomplete, so don't use it
                raise RuntimeError(f"incomplete answer: {data['remark']}")
            return text, len(data['elements'])
        except Exception as e:  # busy server, timeout, bad JSON...
            wait = 5 * (attempt + 1)
            print(f'  failed ({e}); retrying in {wait}s')
            time.sleep(wait)
    sys.exit('All Overpass mirrors failed. Try again later.')


if __name__ == '__main__':
    for query, out in ((QUERY, OUT), (TRANSIT_QUERY, OUT_TRANSIT)):
        text, n = fetch(query)
        out.parent.mkdir(parents=True, exist_ok=True)
        with gzip.open(out, 'wt', encoding='utf-8') as f:
            f.write(text)
        print(f'saved {n} elements to {out}')
