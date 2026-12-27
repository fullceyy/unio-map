/*
 * PŚk Campus Map — application code
 *
 * Flow:
 *   1. fetch data.json (produced by scripts/process.py)
 *   2. convert the compact records into readable `places` objects
 *   3. create the MapLibre map with a style built from that data (buildMapStyle)
 *   4. every time the user changes a category, call render(),
 *      which recomputes the visible places and redraws the list + map
 *
 * On the map, campus buildings and dorms are solid campus colour and stations colour their
 * whole building (BUILDING_CATEGORIES). Everything else (supermarkets, malls, banks) is a dot,
 * because those often sit inside bigger buildings.
 *
 * Click a building or dot for a small card. Press and hold one to open it in Google Maps.
 *
 * State lives in the `state` object below; the UI is always rebuilt from it.
 */

// ---------------------------------------------------------------------------
// Configuration
// ---------------------------------------------------------------------------

/** Categories: id used in data.json, label shown in the UI, colour for dots and buildings. */
const CATEGORIES = [
  { id: "grocery", label: "Supermarkets", color: "#1f9d55" },
  { id: "mall", label: "Malls", color: "#8e44ad" },
  { id: "dorm", label: "Student dorms", color: "#e8685c" }, // dorm buildings keep the campus colour
  { id: "bank", label: "Banks", color: "#1c7ed6" },
  { id: "station", label: "Stations", color: "#0b7285" },
];

/** Categories hidden when the page first loads. */
const CATEGORIES_HIDDEN_BY_DEFAULT = [];

/**
 * Categories drawn by colouring their whole building; all other categories are drawn as dots.
 * Dorms keep the campus colour. If two of these share a building, the first in the list wins.
 */
const BUILDING_CATEGORIES = ["station", "dorm"];

const SELECTED_COLOR = "#e63b2e"; // selected building / dot ring
const LONG_PRESS_MS = 550; // hold this long to open Google Maps
const LONG_PRESS_MAX_MOVE_PX = 8; // moving further than this counts as dragging the map
const TOAST_MS = 3500;
const TRANSIT_COLOR = "#0b7285"; // bus route in the "Getting here" view

/** Ticket facts shown in "Getting here". Check them against ZTM Kielce when you update the site. */
const TICKET_INFO = {
  prices:
    "Single ticket (valid 60 min): 4.00 zł normal, 2.00 zł reduced. 24-hour ticket: 14.00 zł / 7.00 zł.",
  pricesSource: "https://ztm.kielce.pl/Cennik/cennik%20biletow%20obecny.pdf",
  discounts: "https://ztm.kielce.pl/ulgi.html",
  onBoardLines: "13, 24, 103, 108, 112 and 114",
  apps: "moBILET, zBiletem or SkyCash",
  salesPoints: "https://ztm.kielce.pl/punkty-sprzedazy.html",
  planner: "https://sip.ztm.kielce.pl/",
  jakdojade: "https://jakdojade.pl/kielce/trasa/",
};

const MAX_LIST_ITEMS = 300; // longer lists are cut to keep the DOM light
const MOBILE_BREAKPOINT = 760; // px, must match the @media rule in style.css
const START_ZOOM_DESKTOP = 14.6;
const START_ZOOM_MOBILE = 13.9;
const SHEET_PEEK_PX = 168; // phones: height of the collapsed bottom sheet (grip + filters + count)
const SHEET_DRAG_START_PX = 6; // finger movement before a touch on the sheet counts as a drag
const STREET_LABEL_MIN_ZOOM = 14.6; // street-name labels hide below this zoom
const PITCH_3D = 58; // camera tilt in 3D mode (degrees)
const BEARING_3D = -25; // camera rotation in 3D mode (degrees)

/** Map colours for light and dark mode. */
const MAP_PALETTES = {
  light: {
    background: "#eceef1",
    grass: "#d7ecd2",
    wood: "#c5e2bf",
    pitch: "#cde8d6",
    water: "#b9d3f0",
    footpath: "#c3c8d1",
    serviceRoad: "#ffffff",
    minorRoad: "#ffffff",
    majorRoad: "#fde7a6",
    roadCasing: "#c9ced8",
    building: "#d9d6d0",
    campusBuilding: "#f3b1a8",
    rail: "#9aa1ad",
  },
  dark: {
    background: "#151b27",
    grass: "#1c2a22",
    wood: "#1a281f",
    pitch: "#1f2d27",
    water: "#1b2a44",
    footpath: "#3a4257",
    serviceRoad: "#2c3447",
    minorRoad: "#3a4357",
    majorRoad: "#56607a",
    roadCasing: "#0f1420",
    building: "#2a3142",
    campusBuilding: "#7a2a24",
    rail: "#4a5266",
  },
};

const CAMPUS_COLOR = "#e63b2e";

// ---------------------------------------------------------------------------
// State
// ---------------------------------------------------------------------------

const state = {
  data: null, // raw data.json
  places: [], // readable place objects, sorted nearest first (see toPlace)
  enabledCategories: new Set(
    CATEGORIES.map((c) => c.id).filter((id) => !CATEGORIES_HIDDEN_BY_DEFAULT.includes(id)),
  ),
  selectedIndex: -1, // index into state.places, -1 = nothing selected
  selectedBuildingId: null, // building drawn in SELECTED_COLOR, null = none
  is3d: false,
  view: "around", // "around" (places) or "getting" (how to get here)
  originId: "train", // "Getting here": which station you arrive at
  optionIndex: 0, // "Getting here": which bus line is shown
  sheet: "peek", // phones: bottom sheet height, "peek" | "half" | "full"
};

let map = null; // maplibregl.Map
let mapReady = false; // true once the map's first "load" event has fired
let popup = null; // currently open maplibregl.Popup
let buildingsById = new Map(); // building id -> GeoJSON feature (from data.buildings)
let buildingGroups = new Map(); // group id "g" -> [building ids] (one site made of several buildings)
let lastLongPressAt = 0; // timestamp, used to ignore the click that follows a long press
let transitMarkers = []; // labels drawn for the "Getting here" route

// ---------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------

const $ = (selector) => document.querySelector(selector);

const categoryById = Object.fromEntries(CATEGORIES.map((c) => [c.id, c]));

/** Escape text before putting it inside an HTML string (place names come from OSM). */
function escapeHtml(value) {
  const entities = { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" };
  return String(value ?? "").replace(/[&<>"']/g, (ch) => entities[ch]);
}

function formatDistance(meters) {
  return meters < 1000 ? `${Math.round(meters / 10) * 10} m` : `${(meters / 1000).toFixed(1)} km`;
}

function formatMinutes(minutes) {
  return minutes < 1 ? "<1 min" : `${Math.round(minutes)} min`;
}

/** Debug mode: open the site with #debug at the end of the address. Cards then show OSM ids. */
function isDebug() {
  return location.hash === "#debug";
}

function isMobile() {
  return innerWidth < MOBILE_BREAKPOINT;
}

function startZoom() {
  return isMobile() ? START_ZOOM_MOBILE : START_ZOOM_DESKTOP;
}

function isDarkMode() {
  const theme = document.documentElement.dataset.theme; // set by some hosts (e.g. Claude)
  return theme ? theme === "dark" : matchMedia("(prefers-color-scheme: dark)").matches;
}

function currentPalette() {
  return isDarkMode() ? MAP_PALETTES.dark : MAP_PALETTES.light;
}

/** Light/dark switch. The choice is saved, and index.html applies it on the next visit. */
function toggleTheme() {
  const next = isDarkMode() ? "light" : "dark";
  document.documentElement.dataset.theme = next; // the map re-colours itself (see createMap)
  try {
    localStorage.setItem("theme", next);
  } catch {
    // storage can be blocked (private mode); the switch still works for this visit
  }
  updateThemeButtons();
}

/** The switch names the theme it switches to, with a moon or a sun icon. */
function updateThemeButtons() {
  const dark = isDarkMode();
  for (const button of document.querySelectorAll("[data-theme-toggle]")) {
    button.dataset.dark = dark;
    button.querySelector(".theme-label").textContent = dark ? "Light mode" : "Dark mode";
  }
}

/**
 * data.json stores places with short keys to keep the file small.
 * This turns one record into a readable object.
 *
 *   n  name          k  kind (e.g. "Supermarket")   c  category id
 *   m  walk minutes  d  walk distance (m)           ln/lt  longitude/latitude
 *   oc on campus     h  opening hours               s/hn  street / house number
 *   id OSM id, e.g. "n123" (node 123)
 *   b  id of the building the place is inside (missing if it isn't inside one)
 *
 * Buildings in data.buildings have properties: id, h (height m), oc (campus building),
 * for campus buildings n (name) and a (address) when known, and g (group id) when
 * several buildings form one site (see BUILDING_GROUPS in process.py).
 */
function toPlace(record, index) {
  return {
    index,
    osmId: record.id, // shown in cards in debug mode
    name: record.n,
    kind: record.k,
    category: record.c,
    walkMinutes: record.m,
    walkMeters: record.d,
    lngLat: [record.ln, record.lt],
    onCampus: record.oc,
    openingHours: record.h || "",
    address: record.s ? record.s + (record.hn ? " " + record.hn : "") : "",
    buildingId: record.b ?? null,
  };
}

/**
 * Google Maps search link:
 *   - with an address: "name, address, Kielce" (Google usually finds the exact business)
 *   - with a real name only: "name, Kielce"
 *   - a generic name equal to its kind (e.g. "Bank"): the coordinates, which drops a pin on the spot
 */
function googleMapsUrl(name, address, lngLat, kind = "") {
  let query;
  if (address) query = `${name}, ${address}, Kielce`;
  else if (name && name !== kind) query = `${name}, Kielce`;
  else query = `${lngLat[1]},${lngLat[0]}`;
  return `https://www.google.com/maps/search/?api=1&query=${encodeURIComponent(query)}`;
}

/** MapLibre expression: colour a feature by its "category" property ("selected" = red). */
function categoryColorExpression() {
  return [
    "match",
    ["get", "category"],
    "selected",
    SELECTED_COLOR,
    ...CATEGORIES.flatMap((c) => [c.id, c.color]),
    "#888888",
  ];
}

/** The building plus the other buildings of its group (property "g"), if it has one. */
function buildingAndGroup(buildingId) {
  const building = buildingsById.get(buildingId);
  const group = building && building.properties.g;
  return group === undefined || group === null ? [buildingId] : buildingGroups.get(group);
}

/** True if the place is drawn by colouring its building (a station or dorm we have the building of). */
function drawnAsBuilding(place) {
  return BUILDING_CATEGORIES.includes(place.category) && buildingsById.has(place.buildingId);
}

/** Places inside a building, best first: building categories, then the mall itself, then nearest. */
function placesInBuilding(buildingId, indexes) {
  const rank = (place) => {
    const i = BUILDING_CATEGORIES.indexOf(place.category);
    return (i < 0 ? 99 : i) * 2 + (place.kind === "Shopping mall" ? 0 : 1);
  };
  return indexes
    .map((i) => state.places[i])
    .filter((place) => place.buildingId === buildingId)
    .sort((a, b) => rank(a) - rank(b) || a.walkMinutes - b.walkMinutes);
}

/** The station or dorm that a building (or its group) stands for, if any (ignores filters). */
function buildingPlace(buildingId) {
  const ids = buildingAndGroup(buildingId);
  return state.places.find((place) => ids.includes(place.buildingId) && drawnAsBuilding(place));
}

// ---------------------------------------------------------------------------
// Map style
// ---------------------------------------------------------------------------

/**
 * Builds the MapLibre style: every data layer from data.json is a GeoJSON source,
 * and the layers are drawn bottom to top in the order listed.
 */
function buildMapStyle() {
  const data = state.data;
  const colors = currentPalette();
  const emptyCollection = { type: "FeatureCollection", features: [] };
  const roundLines = { "line-cap": "round", "line-join": "round" };
  const byZoom = (...stops) => ["interpolate", ["linear"], ["zoom"], ...stops];

  const placeFeatures = state.places.map((place) => ({
    type: "Feature",
    properties: { index: place.index, category: place.category },
    geometry: { type: "Point", coordinates: place.lngLat },
  }));

  return {
    version: 8,
    sources: {
      green: { type: "geojson", data: data.green },
      water: { type: "geojson", data: data.water },
      rail: { type: "geojson", data: data.rail },
      roads: { type: "geojson", data: data.roads },
      buildings: { type: "geojson", data: data.buildings },
      campus: { type: "geojson", data: data.campus },
      // Buildings coloured by the places inside them; rebuilt by render().
      highlightedBuildings: { type: "geojson", data: emptyCollection },
      // "Getting here": bus route and the walks to/from the stops; filled by showGettingHereOnMap()
      transitRoute: { type: "geojson", data: emptyCollection },
      transitWalk: { type: "geojson", data: emptyCollection },
      places: { type: "geojson", data: { type: "FeatureCollection", features: placeFeatures } },
    },
    layers: [
      { id: "background", type: "background", paint: { "background-color": colors.background } },

      // --- land cover ---
      {
        id: "green",
        type: "fill",
        source: "green",
        paint: { "fill-color": greenColorExpression(colors) },
      },
      { id: "water", type: "fill", source: "water", paint: { "fill-color": colors.water } },

      // --- roads: road class is stored in property "c" (path / service / minor / major) ---
      {
        id: "footpaths",
        type: "line",
        source: "roads",
        filter: ["==", ["get", "c"], "path"],
        paint: {
          "line-color": colors.footpath,
          "line-width": byZoom(14, 0.6, 18, 2),
          "line-dasharray": [2, 1.5],
        },
      },
      {
        id: "minor-roads-casing",
        type: "line",
        source: "roads",
        filter: ["in", ["get", "c"], ["literal", ["minor", "service"]]],
        layout: roundLines,
        paint: { "line-color": colors.roadCasing, "line-width": byZoom(13, 1.5, 18, 13) },
      },
      {
        id: "service-roads",
        type: "line",
        source: "roads",
        filter: ["==", ["get", "c"], "service"],
        layout: roundLines,
        paint: { "line-color": colors.serviceRoad, "line-width": byZoom(13, 0.6, 18, 7) },
      },
      {
        id: "minor-roads",
        type: "line",
        source: "roads",
        filter: ["==", ["get", "c"], "minor"],
        layout: roundLines,
        paint: { "line-color": colors.minorRoad, "line-width": byZoom(13, 1, 18, 11) },
      },
      {
        id: "major-roads-casing",
        type: "line",
        source: "roads",
        filter: ["==", ["get", "c"], "major"],
        layout: roundLines,
        paint: { "line-color": colors.roadCasing, "line-width": byZoom(12, 3, 18, 22) },
      },
      {
        id: "major-roads",
        type: "line",
        source: "roads",
        filter: ["==", ["get", "c"], "major"],
        layout: roundLines,
        paint: { "line-color": colors.majorRoad, "line-width": byZoom(12, 2, 18, 19) },
      },
      {
        id: "rail",
        type: "line",
        source: "rail",
        paint: { "line-color": colors.rail, "line-width": 2, "line-dasharray": [3, 2] },
      },

      // --- campus outline ---
      {
        id: "campus-fill",
        type: "fill",
        source: "campus",
        paint: { "fill-color": CAMPUS_COLOR, "fill-opacity": 0.16 },
      },
      {
        id: "campus-outline",
        type: "line",
        source: "campus",
        paint: { "line-color": CAMPUS_COLOR, "line-width": 2.5 },
      },

      // --- buildings, extruded by height "h"; "oc" = on campus ---
      // Highlighted buildings are filtered out of this layer by render() and drawn by the next one.
      {
        id: "buildings",
        type: "fill-extrusion",
        source: "buildings",
        paint: {
          "fill-extrusion-color": buildingColorExpression(colors),
          "fill-extrusion-height": ["get", "h"],
          "fill-extrusion-opacity": 0.92,
        },
      },
      {
        id: "highlighted-buildings",
        type: "fill-extrusion",
        source: "highlightedBuildings",
        paint: {
          "fill-extrusion-color": categoryColorExpression(),
          "fill-extrusion-height": ["get", "h"],
          "fill-extrusion-opacity": 0.95,
        },
      },

      // --- "Getting here": dashed walks, then the bus route (white casing under the line) ---
      {
        id: "transit-walk",
        type: "line",
        source: "transitWalk",
        layout: roundLines,
        paint: { "line-color": "#555c6b", "line-width": 3, "line-dasharray": [1, 1.6] },
      },
      {
        id: "transit-route-casing",
        type: "line",
        source: "transitRoute",
        layout: roundLines,
        paint: { "line-color": "#ffffff", "line-width": 10 },
      },
      {
        id: "transit-route",
        type: "line",
        source: "transitRoute",
        layout: roundLines,
        paint: { "line-color": TRANSIT_COLOR, "line-width": 6 },
      },

      // --- places that are not inside a building: dots ---
      {
        id: "places",
        type: "circle",
        source: "places",
        paint: {
          "circle-color": categoryColorExpression(),
          "circle-radius": byZoom(13, 3, 16, 6, 18, 9),
          "circle-stroke-color": "#ffffff",
          "circle-stroke-width": 1.3,
        },
      },
      {
        id: "selected-place",
        type: "circle",
        source: "places",
        filter: ["==", ["get", "index"], -1], // updated by selectPlace()
        paint: {
          "circle-color": categoryColorExpression(),
          "circle-radius": 11,
          "circle-stroke-color": SELECTED_COLOR,
          "circle-stroke-width": 3.5,
        },
      },
    ],
  };
}

function greenColorExpression(colors) {
  return ["match", ["get", "k"], "wood", colors.wood, "pitch", colors.pitch, colors.grass];
}

function buildingColorExpression(colors) {
  return ["case", ["get", "oc"], colors.campusBuilding, colors.building];
}

/** Re-colour the map when the light/dark theme changes. */
function applyPaletteToMap() {
  if (!mapReady) return;
  const colors = currentPalette();
  const setPaint = (layer, property, value) =>
    map.getLayer(layer) && map.setPaintProperty(layer, property, value);

  setPaint("background", "background-color", colors.background);
  setPaint("green", "fill-color", greenColorExpression(colors));
  setPaint("water", "fill-color", colors.water);
  setPaint("rail", "line-color", colors.rail);
  setPaint("footpaths", "line-color", colors.footpath);
  setPaint("service-roads", "line-color", colors.serviceRoad);
  setPaint("minor-roads", "line-color", colors.minorRoad);
  setPaint("major-roads", "line-color", colors.majorRoad);
  setPaint("major-roads-casing", "line-color", colors.roadCasing);
  setPaint("minor-roads-casing", "line-color", colors.roadCasing);
  setPaint("buildings", "fill-extrusion-color", buildingColorExpression(colors));
}

// ---------------------------------------------------------------------------
// Filtering and rendering
// ---------------------------------------------------------------------------

/** Indexes of the places in the enabled categories. */
function visiblePlaceIndexes() {
  return state.places
    .filter((place) => state.enabledCategories.has(place.category))
    .map((place) => place.index);
}

/**
 * Map part of render(): colours the buildings of visible stations (and the selected building),
 * and draws every other visible place as a dot.
 */
function renderMapPlaces(visible) {
  const categoryByBuilding = new Map(); // building id -> category that colours it
  const dotIndexes = [];

  for (const index of visible) {
    const place = state.places[index];
    if (!drawnAsBuilding(place)) {
      dotIndexes.push(index);
      continue;
    }
    // Campus buildings (incl. dorms) always keep the campus colour; their card still opens on click.
    if (buildingsById.get(place.buildingId).properties.oc) continue;
    // A site made of several buildings (e.g. station hall + platform roofs) is coloured as a whole.
    const rank = (c) => BUILDING_CATEGORIES.indexOf(c);
    for (const id of buildingAndGroup(place.buildingId)) {
      const current = categoryByBuilding.get(id);
      if (current === undefined || rank(place.category) < rank(current))
        categoryByBuilding.set(id, place.category);
    }
  }
  // The selected building is always drawn, in red, even if its category is filtered out.
  // A building that is part of a group (e.g. the laser centre) is selected together with its group.
  if (state.selectedBuildingId !== null) {
    for (const id of buildingAndGroup(state.selectedBuildingId)) categoryByBuilding.set(id, "selected");
  }

  const highlighted = [...categoryByBuilding].map(([id, category]) => {
    const building = buildingsById.get(id);
    return {
      type: "Feature",
      properties: { id, h: building.properties.h, category },
      geometry: building.geometry,
    };
  });

  map.getSource("highlightedBuildings").setData({ type: "FeatureCollection", features: highlighted });
  map.setFilter("buildings", ["!", ["in", ["get", "id"], ["literal", [...categoryByBuilding.keys()]]]]);
  map.setFilter("places", ["in", ["get", "index"], ["literal", dotIndexes]]);
}

/** Rebuilds the list, the counters and the map from `state`. */
function render() {
  const visible = visiblePlaceIndexes();

  if (map && map.getLayer("places")) {
    renderMapPlaces(state.view === "around" ? visible : []);
  }

  $("#count").textContent = visible.length
    ? `${visible.length} place${visible.length === 1 ? "" : "s"}, nearest first`
    : "";

  $("#list").innerHTML = visible.length
    ? visible.slice(0, MAX_LIST_ITEMS).map(listItemHtml).join("") +
      (visible.length > MAX_LIST_ITEMS
        ? `<div class="empty">Showing the nearest ${MAX_LIST_ITEMS}. Turn off some categories to see more.</div>`
        : "")
    : `<div class="empty">No category selected. Tap one above to show its places.</div>`;

  for (const chip of document.querySelectorAll("#categories .chip")) {
    chip.setAttribute("aria-pressed", state.enabledCategories.has(chip.dataset.category));
  }
}

function listItemHtml(index) {
  const place = state.places[index];
  const subtitle = [place.kind, place.address].filter(Boolean).join(" · ");
  const isSelected = index === state.selectedIndex;

  return `
    <button class="item${isSelected ? " on" : ""}" data-index="${index}">
      <span class="dot" style="background:${categoryById[place.category].color}"></span>
      <span>
        <b>${escapeHtml(place.name)}</b>
        <small>${escapeHtml(subtitle)}</small>
      </span>
      <span class="time">
        <b>${place.onCampus ? "on campus" : formatMinutes(place.walkMinutes)}</b>
        <small>${place.onCampus ? "" : formatDistance(place.walkMeters)}</small>
      </span>
    </button>`;
}

/** Small info card for a place. `others` = other visible places in the same building. */
function placeCardHtml(place, others = []) {
  const walk = place.onCampus
    ? "On campus"
    : `${formatMinutes(place.walkMinutes)} walk · ${formatDistance(place.walkMeters)}`;
  const alsoHere = others.length
    ? `<p class="card-also">Also here: ${others
        .slice(0, 3)
        .map((p) => escapeHtml(p.name))
        .join(", ")}${others.length > 3 ? ` +${others.length - 3} more` : ""}</p>`
    : "";

  return `
    <div class="card">
      <h3>${escapeHtml(place.name)}</h3>
      <p class="card-kind">${escapeHtml(place.kind)}</p>
      <p class="card-walk">${walk}</p>
      ${place.address ? `<p>${escapeHtml(place.address)}</p>` : ""}
      ${place.openingHours ? `<p>Hours: ${escapeHtml(place.openingHours)}</p>` : ""}
      ${alsoHere}
      ${isDebug() ? `<p class="card-debug">OSM id: ${escapeHtml(place.osmId)}</p>` : ""}
      <a class="card-link" href="${escapeHtml(googleMapsUrl(place.name, place.address, place.lngLat, place.kind))}"
         target="_blank" rel="noopener">Open in Google Maps ↗</a>
    </div>`;
}

/** Small info card for a campus building that has no place attached. */
function campusBuildingCardHtml(properties, lngLat) {
  const name = properties.n || "Campus building";
  return `
    <div class="card">
      <h3>${escapeHtml(name)}</h3>
      <p class="card-kind">PŚk campus building</p>
      ${properties.a ? `<p>${escapeHtml(properties.a)}</p>` : ""}
      <a class="card-link"
         href="${escapeHtml(googleMapsUrl(properties.n || "Politechnika Świętokrzyska", properties.a, lngLat))}"
         target="_blank" rel="noopener">Open in Google Maps ↗</a>
    </div>`;
}

// ---------------------------------------------------------------------------
// Selecting
// ---------------------------------------------------------------------------

function openCard(lngLat, html) {
  if (popup) popup.remove(); // its "close" handler clears the old selection first
  // closeOnClick is off: onMapClick() decides when a click should close the card.
  popup = new maplibregl.Popup({ offset: 14, maxWidth: "240px", closeOnClick: false })
    .setLngLat(lngLat)
    .setHTML(html)
    .addTo(map);
  popup.on("close", clearSelection);
}

function clearSelection() {
  state.selectedIndex = -1;
  state.selectedBuildingId = null;
  if (!map) return;
  map.setFilter("selected-place", ["==", ["get", "index"], -1]);
  render();
}

/**
 * Selects a place: colours its building red (stations, dorms) or rings its dot, opens its card and
 * (optionally) flies to it.
 */
function selectPlace(index, flyToIt = true) {
  const place = state.places[index];
  const others =
    place.buildingId === null
      ? []
      : placesInBuilding(place.buildingId, visiblePlaceIndexes()).filter((p) => p.index !== index);

  openCard(place.lngLat, placeCardHtml(place, others));

  // A station or dorm turns its building red; any other place gets a red ring around its dot.
  const asBuilding = drawnAsBuilding(place);
  state.selectedIndex = index;
  state.selectedBuildingId = asBuilding ? place.buildingId : null;
  map.setFilter("selected-place", ["==", ["get", "index"], asBuilding ? -1 : index]);

  if (flyToIt) {
    map.easeTo({
      center: place.lngLat,
      zoom: Math.max(map.getZoom(), 16.5),
      offset: mapCenterOffset(),
      duration: 900,
    });
  }

  render();

  const row = document.querySelector(`.item[data-index="${index}"]`);
  if (row && !isMobile()) row.scrollIntoView({ block: "nearest", behavior: "smooth" });
}

/** Selects a campus building that has no place attached: red building + small card. */
function selectCampusBuilding(feature, lngLat) {
  openCard(lngLat, campusBuildingCardHtml(feature.properties, lngLat));
  state.selectedIndex = -1;
  state.selectedBuildingId = feature.properties.id;
  render();
}

// ---------------------------------------------------------------------------
// What is under the pointer
// ---------------------------------------------------------------------------

/**
 * Finds what the user clicked or held on. Returns one of:
 *   { kind: "place", place }               a highlighted building or a dot
 *   { kind: "campus", feature }            a campus building without a place
 *   { kind: "building" }                   any other building
 *   null                                   empty map
 */
function thingAt(point) {
  const features = map.queryRenderedFeatures(point, {
    layers: ["places", "highlighted-buildings", "buildings"],
  });
  for (const feature of features) {
    if (feature.layer.id === "places") {
      return { kind: "place", place: state.places[feature.properties.index] };
    }
    // A coloured or campus building: the station/dorm it stands for, else the campus building itself.
    const id = feature.properties.id;
    const building = buildingsById.get(id);
    const place = buildingPlace(id);
    if (place) return { kind: "place", place };
    if (building && building.properties.oc) return { kind: "campus", feature: building };
    return { kind: "building" };
  }
  return null;
}

function onMapClick(event) {
  if (performance.now() - lastLongPressAt < 500) return; // this click ends a long press
  const thing = thingAt(event.point);
  if (!thing || thing.kind === "building") {
    if (popup) popup.remove(); // clicking empty map or an ordinary building closes the card
    return;
  }
  if (thing.kind === "place") selectPlace(thing.place.index, false);
  else if (thing.kind === "campus") selectCampusBuilding(thing.feature, event.lngLat.toArray());
}

function onLongPress(point) {
  lastLongPressAt = performance.now();
  const thing = thingAt(point);
  if (!thing) return;

  let url = null;
  if (thing.kind === "place") {
    url = googleMapsUrl(thing.place.name, thing.place.address, thing.place.lngLat, thing.place.kind);
  } else if (thing.kind === "campus") {
    const p = thing.feature.properties;
    url = googleMapsUrl(p.n || "Politechnika Świętokrzyska", p.a, map.unproject(point).toArray());
  }

  if (!url) {
    showToast("No details for this building on our map. Try finding it on Google Maps yourself.");
    return;
  }
  const opened = window.open(url, "_blank");
  if (opened) opened.opener = null;
  else showToast("Your browser blocked the new tab. Use “Open in Google Maps” in the card instead.");
}

/** Detects press-and-hold on the map (mouse or touch) without a library. */
function setUpLongPress() {
  const canvas = map.getCanvasContainer();
  let press = null; // { x, y, time, pointerId }

  canvas.addEventListener("pointerdown", (event) => {
    if (event.button !== 0 || press) {
      press = null; // right button, or a second finger (pinch): not a long press
      return;
    }
    press = { x: event.clientX, y: event.clientY, time: performance.now(), pointerId: event.pointerId };
  });
  canvas.addEventListener("pointermove", (event) => {
    if (!press || event.pointerId !== press.pointerId) return;
    if (Math.hypot(event.clientX - press.x, event.clientY - press.y) > LONG_PRESS_MAX_MOVE_PX) press = null;
  });
  canvas.addEventListener("pointerup", (event) => {
    if (!press || event.pointerId !== press.pointerId) return;
    const held = performance.now() - press.time;
    press = null;
    if (held < LONG_PRESS_MS) return;
    const rect = canvas.getBoundingClientRect();
    onLongPress(new maplibregl.Point(event.clientX - rect.left, event.clientY - rect.top));
  });
  canvas.addEventListener("pointercancel", () => (press = null));
  // A long press on a phone would otherwise open the browser's context menu.
  canvas.addEventListener("contextmenu", (event) => event.preventDefault());
}

let toastTimer = null;
function showToast(message) {
  const toast = $("#toast");
  toast.textContent = message;
  toast.hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => (toast.hidden = true), TOAST_MS);
}

// ---------------------------------------------------------------------------
// "Getting here" view: from the railway / bus station to campus by bus
// ---------------------------------------------------------------------------

function currentOrigin() {
  return state.data.gettingHere.find((o) => o.id === state.originId);
}

function lineBadge(option) {
  return `<span class="line-badge${option.night ? " night" : ""}">${escapeHtml(option.line)}</span>`;
}

/** Builds the panel: station switch, one card per direct line (the selected one expanded), tickets. */
function renderGettingHere() {
  const origin = currentOrigin();

  $("#origins").innerHTML = state.data.gettingHere
    .map(
      (o) =>
        `<button data-origin="${escapeHtml(o.id)}" aria-pressed="${o.id === state.originId}">${escapeHtml(o.short)}</button>`,
    )
    .join("");

  $("#options").innerHTML = origin.options.length
    ? origin.options.map((option, i) => optionCardHtml(origin, option, i)).join("")
    : `<p class="empty">No direct bus found in the map data. Use the journey planner below.</p>`;

  $("#tickets").innerHTML = ticketsHtml();
}

function optionCardHtml(origin, option, i) {
  const open = i === state.optionIndex;
  const summary = `
    <span class="option-head">
      ${lineBadge(option)}
      <span>
        <b>towards ${escapeHtml(option.towards)}</b>
        <small>from “${escapeHtml(option.board)}” · ${option.stops} stop${option.stops === 1 ? "" : "s"}${
          option.night ? " · night bus" : ""
        }</small>
      </span>
    </span>`;
  if (!open) return `<button class="option" data-option="${i}">${summary}</button>`;

  const ride = option.rideMeters ? ` (about ${formatDistance(option.rideMeters)})` : "";
  return `
    <div class="option open">
      ${summary}
      <ol class="steps">
        <li>Walk about ${formatDistance(option.walkTo)} from ${escapeHtml(origin.name)} to the stop
            <b>“${escapeHtml(option.board)}”</b>.</li>
        <li>Take bus ${lineBadge(option)} towards <b>${escapeHtml(option.towards)}</b> and ride
            ${option.stops} stop${option.stops === 1 ? "" : "s"}${ride}.</li>
        <li>Get off at <b>“${escapeHtml(option.alight)}”</b>. The campus is about
            ${formatDistance(Math.max(option.walkFrom, 10))} away.</li>
      </ol>
    </div>`;
}

function ticketsHtml() {
  const t = TICKET_INFO;
  const link = (url, text) => `<a href="${escapeHtml(url)}" target="_blank" rel="noopener">${text}</a>`;
  return `
    <h2>Buying a ticket</h2>
    <ul>
      <li><b>On the bus:</b> on the electric buses (lines ${t.onBoardLines}) press “Kup bilet” on the
          validator and tap a contactless card, phone or watch.</li>
      <li><b>In an app:</b> ${t.apps}.</li>
      <li><b>Paper tickets:</b> at ${link(t.salesPoints, "ZTM sales points")}.</li>
    </ul>
    <p>${t.prices} Reduced fares are only for people entitled to them (${link(t.discounts, "see ZTM discounts")}).
       ${link(t.pricesSource, "Price list")}</p>
    <p class="tickets-note">Bus lines come from OpenStreetMap and can change. Check the live timetable before you
       travel: ${link(t.planner, "ZTM journey planner")} or ${link(t.jakdojade, "Jakdojade")}.</p>`;
}

/** Draws the selected option on the map: walk to the stop, the bus ride, the walk to campus. */
function showGettingHereOnMap() {
  clearTransitMap();
  const origin = currentOrigin();
  const option = origin.options[state.optionIndex];
  if (!option) return;

  const line = (coords) => ({
    type: "Feature",
    properties: {},
    geometry: { type: "LineString", coordinates: coords },
  });
  const nearestCampusPoint = state.data.center; // the badge "PŚk campus" sits here
  map.getSource("transitWalk").setData({
    type: "FeatureCollection",
    features: [line([origin.ll, option.boardLL]), line([option.alightLL, nearestCampusPoint])],
  });
  map.getSource("transitRoute").setData({
    type: "FeatureCollection",
    features: option.path ? [line(option.path)] : [],
  });

  transitMarkers = [
    addTextMarker(origin.short, origin.ll, "transit-label origin"),
    addTextMarker(`${option.board} · bus ${option.line}`, option.boardLL, "transit-label stop"),
    addTextMarker(`Get off: ${option.alight}`, option.alightLL, "transit-label stop"),
  ];

  const bounds = new maplibregl.LngLatBounds(origin.ll, origin.ll);
  for (const point of [...(option.path || []), option.boardLL, option.alightLL, nearestCampusPoint]) {
    bounds.extend(point);
  }
  map.fitBounds(bounds, {
    padding: isMobile()
      ? { top: 60, bottom: visibleSheetHeight() + 24, left: 70, right: 70 } // room for the stop labels
      : { top: 80, bottom: 70, left: 60, right: 60 },
    maxZoom: 16,
    duration: 900,
  });
}

function clearTransitMap() {
  for (const marker of transitMarkers) marker.remove();
  transitMarkers = [];
  if (!map || !map.getSource("transitRoute")) return;
  const empty = { type: "FeatureCollection", features: [] };
  map.getSource("transitRoute").setData(empty);
  map.getSource("transitWalk").setData(empty);
}

/** Switches between the "Around campus" and "Getting here" views. */
function setView(view) {
  state.view = view;
  $("#tab-around").setAttribute("aria-selected", view === "around");
  $("#tab-getting").setAttribute("aria-selected", view === "getting");
  $("#view-around").hidden = view !== "around";
  $("#view-getting").hidden = view !== "getting";
  if (popup) popup.remove();

  if (view === "getting") {
    setSheet("half"); // phones: room for the bus options, route still visible above
    renderGettingHere();
    if (mapReady) showGettingHereOnMap();
  } else {
    setSheet("peek");
    clearTransitMap();
    recenterMap();
  }
  render();
}

function recenterMap(duration = 800) {
  map.easeTo({ center: state.data.center, zoom: startZoom(), offset: mapCenterOffset(), duration });
}

// ---------------------------------------------------------------------------
// Phone bottom sheet
// ---------------------------------------------------------------------------
// On phones the panel is a sheet over the bottom of the map with three heights. Its height is the
// CSS variable --sheet-h, which the map controls, legend and toast also use to stay above it.

function sheetHeights() {
  const available = innerHeight - $(".panel-header").offsetHeight - $(".tabs").offsetHeight;
  return {
    peek: Math.min(SHEET_PEEK_PX, available),
    half: Math.round(available * 0.5),
    full: Math.round(available - 12), // a strip of map stays visible
  };
}

function setSheet(name) {
  state.sheet = name;
  $(".panel").dataset.sheet = name;
  if (isMobile()) {
    document.documentElement.style.setProperty("--sheet-h", `${sheetHeights()[name]}px`);
  } else {
    document.documentElement.style.removeProperty("--sheet-h");
  }
}

function visibleSheetHeight() {
  return isMobile() ? sheetHeights()[state.sheet] : 0;
}

/** Camera offset that centres a point in the part of the map not covered by the sheet. */
function mapCenterOffset() {
  return [0, -visibleSheetHeight() / 2];
}

/**
 * Drag the grip (or the filters / count row) up or down; it snaps to the nearest height. A short
 * tap on the grip or the count row opens or closes the sheet instead.
 */
function setUpSheetDrag() {
  const panel = $(".panel");
  const grabZones = ".sheet-handle, .controls, .count, .origins, .getting-intro";
  let drag = null;
  let swallowNextClick = false;

  panel.addEventListener("pointerdown", (event) => {
    if (!isMobile() || !event.target.closest(grabZones)) return;
    drag = { id: event.pointerId, startY: event.clientY, startHeight: panel.offsetHeight, moved: false };
    // Follow the pointer on the whole window: a drag soon leaves the sheet (most of all with a mouse).
    addEventListener("pointermove", onMove);
    addEventListener("pointerup", finish);
    addEventListener("pointercancel", finish);
  });

  const onMove = (event) => {
    if (!drag || event.pointerId !== drag.id) return;
    const dy = event.clientY - drag.startY;
    if (!drag.moved) {
      if (Math.abs(dy) < SHEET_DRAG_START_PX) return;
      drag.moved = true;
      document.documentElement.classList.add("sheet-dragging"); // no transitions while following the finger
    }
    const heights = sheetHeights();
    const height = Math.min(heights.full, Math.max(heights.peek * 0.7, drag.startHeight - dy));
    document.documentElement.style.setProperty("--sheet-h", `${height}px`);
  };

  const finish = (event) => {
    if (!drag || event.pointerId !== drag.id) return;
    const { moved, startY } = drag;
    drag = null;
    removeEventListener("pointermove", onMove);
    removeEventListener("pointerup", finish);
    removeEventListener("pointercancel", finish);
    if (!moved) {
      if (event.type === "pointerup" && event.target.closest(".sheet-handle, .count")) {
        setSheet(state.sheet === "peek" ? "half" : "peek");
      }
      return;
    }
    document.documentElement.classList.remove("sheet-dragging");
    swallowNextClick = true; // the release must not also press a filter chip
    setTimeout(() => (swallowNextClick = false), 0);

    // Snap to the nearest height; a clear swipe always moves at least one step.
    const names = ["peek", "half", "full"];
    const heights = sheetHeights();
    const current = panel.offsetHeight;
    let target = names.reduce((best, name) =>
      Math.abs(heights[name] - current) < Math.abs(heights[best] - current) ? name : best,
    );
    const dy = event.clientY - startY;
    if (target === state.sheet && Math.abs(dy) > 40) {
      const step = dy < 0 ? 1 : -1;
      target = names[Math.min(2, Math.max(0, names.indexOf(state.sheet) + step))];
    }
    setSheet(target);
  };
  panel.addEventListener(
    "click",
    (event) => {
      if (!swallowNextClick) return;
      event.stopPropagation();
      event.preventDefault();
    },
    true,
  );

  // Keep the heights right when the phone rotates or the browser bars show/hide.
  addEventListener("resize", () => setSheet(state.sheet));
}

// ---------------------------------------------------------------------------
// Start-up
// ---------------------------------------------------------------------------

function renderCategoryChips() {
  $("#categories").innerHTML = CATEGORIES.map((category) => {
    const count = state.places.filter((place) => place.category === category.id).length;
    return `
      <button class="chip" data-category="${category.id}" aria-pressed="false">
        <span class="dot" style="background:${category.color}"></span>${category.label}<em>${count}</em>
      </button>`;
  }).join("");
}

/** HTML marker pinned to a map position (used for labels, since the map has no font files). */
function addTextMarker(text, lngLat, className, rotationDegrees = 0) {
  const element = document.createElement("div");
  element.className = className;
  element.textContent = text;
  return new maplibregl.Marker({
    element,
    rotation: rotationDegrees,
    rotationAlignment: "map",
    pitchAlignment: "viewport",
  })
    .setLngLat(lngLat)
    .addTo(map);
}

function addMapLabels() {
  const data = state.data;

  for (const label of data.labels) {
    addTextMarker(label.n, [label.ln, label.lt], "street-label", label.a);
  }
  addTextMarker("PŚk campus", data.center, "campus-label");

  const updateLabelVisibility = () =>
    $("#map").classList.toggle("zoomed-out", map.getZoom() < STREET_LABEL_MIN_ZOOM);
  map.on("zoom", updateLabelVisibility);
  updateLabelVisibility();
}

function createMap() {
  const center = state.data.center;

  map = new maplibregl.Map({
    container: "map",
    style: buildMapStyle(),
    center,
    zoom: startZoom(),
    minZoom: 13,
    maxZoom: 19,
    // Keep the camera near the area covered by data.json.
    maxBounds: [
      [center[0] - 0.05, center[1] - 0.03],
      [center[0] + 0.05, center[1] + 0.03],
    ],
    attributionControl: {
      compact: true,
      customAttribution:
        '© <a href="https://www.openstreetmap.org/copyright" target="_blank">OpenStreetMap</a> contributors',
    },
  });

  map.addControl(new maplibregl.NavigationControl({ visualizePitch: true }), "bottom-right"); // hidden on phones (pinch instead)

  map.on("load", () => {
    mapReady = true;
    $("#status").remove();
    addMapLabels();
    render();
    if (isMobile()) {
      recenterMap(0); // centre campus above the bottom sheet
      showFirstVisitHint();
    }
    if (state.view === "getting") showGettingHereOnMap(); // switched before the map finished loading
  });

  map.on("click", onMapClick);
  setUpLongPress();

  // Pointer cursor over anything clickable.
  map.on("mousemove", (event) => {
    const thing = thingAt(event.point);
    map.getCanvas().style.cursor = thing && thing.kind !== "building" ? "pointer" : "";
  });

  // Follow light/dark theme changes.
  new MutationObserver(applyPaletteToMap).observe(document.documentElement, {
    attributes: true,
    attributeFilter: ["data-theme"],
  });
  matchMedia("(prefers-color-scheme: dark)").addEventListener("change", () => {
    applyPaletteToMap();
    updateThemeButtons();
  });
}

/** Phones have no room for the subtitle, so its hint is shown once as a toast instead. */
function showFirstVisitHint() {
  try {
    if (localStorage.getItem("hintShown")) return;
    localStorage.setItem("hintShown", "1");
  } catch {
    return;
  }
  showToast("Tap a place for details, press and hold it to open Google Maps");
}

function init(data) {
  state.data = data;
  state.places = data.pois.map(toPlace);
  buildingsById = new Map(data.buildings.features.map((feature) => [feature.properties.id, feature]));
  for (const feature of data.buildings.features) {
    const group = feature.properties.g;
    if (group === undefined) continue;
    if (!buildingGroups.has(group)) buildingGroups.set(group, []);
    buildingGroups.get(group).push(feature.properties.id);
  }
  renderCategoryChips();
  createMap();
  render();
}

// ---------------------------------------------------------------------------
// UI events
// ---------------------------------------------------------------------------

$("#categories").addEventListener("click", (event) => {
  const chip = event.target.closest(".chip");
  if (!chip) return;
  const id = chip.dataset.category;
  if (state.enabledCategories.has(id)) state.enabledCategories.delete(id);
  else state.enabledCategories.add(id);
  render();
});

$("#list").addEventListener("click", (event) => {
  const item = event.target.closest(".item");
  if (!item) return;
  if (isMobile()) setSheet("peek"); // phones: lower the sheet so the place and its card are visible
  selectPlace(Number(item.dataset.index));
});

$("#tab-around").addEventListener("click", () => setView("around"));
$("#tab-getting").addEventListener("click", () => setView("getting"));

$("#origins").addEventListener("click", (event) => {
  const button = event.target.closest("button");
  if (!button) return;
  state.originId = button.dataset.origin;
  state.optionIndex = 0;
  renderGettingHere();
  showGettingHereOnMap();
});

$("#options").addEventListener("click", (event) => {
  const card = event.target.closest(".option[data-option]");
  if (!card) return;
  state.optionIndex = Number(card.dataset.option);
  renderGettingHere();
  showGettingHereOnMap();
});

$("#toggle-3d").addEventListener("click", (event) => {
  state.is3d = !state.is3d;
  const button = event.currentTarget;
  button.setAttribute("aria-pressed", state.is3d);
  button.textContent = state.is3d ? "2D view" : "3D view";
  map.easeTo({ pitch: state.is3d ? PITCH_3D : 0, bearing: state.is3d ? BEARING_3D : 0, duration: 900 });
});

$("#recenter").addEventListener("click", () => recenterMap());

for (const button of document.querySelectorAll("[data-theme-toggle]")) {
  button.addEventListener("click", toggleTheme);
}

updateThemeButtons();
setSheet("peek");
setUpSheetDrag();

// ---------------------------------------------------------------------------
// Go
// ---------------------------------------------------------------------------

fetch("data.json")
  .then((response) => {
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    return response.json();
  })
  .then(init)
  .catch((error) => {
    $("#status").textContent = "Could not load the map data.";
    $("#count").textContent = "";
    console.error(error);
  });
