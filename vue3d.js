// Vue 3D de la zone affichée : relief, bâtiments en volume et hauteur d'eau posée sur le terrain.
// Chargé seulement à l'ouverture de la vue 3D. Les données viennent de 3d/ (chaine/13_vue_3d.py)
// et l'état de la carte (eau, surfaces, bâtiments touchés) de la page, par l'objet `api`.
import {WebGLRenderer, Scene, PerspectiveCamera, Mesh, BufferGeometry, Float32BufferAttribute, MeshLambertMaterial, MeshBasicMaterial,
  CanvasTexture, SRGBColorSpace, HemisphereLight, DirectionalLight, Color, ShapeUtils, Vector2, Vector3, DoubleSide,
  Raycaster, OrbitControls} from './lib/three3d.min.js';

let api, R, scene, cam, ctl, idx, terrain, skirt, bats, tex, texCv, win, ex = 1, live = false, dirty = true, busy = 0;
const cache = new Map();
const load = (k, f) => { if (!cache.has(k)) cache.set(k, f()); return cache.get(k); };

async function png(url) {
  const im = new Image(); im.src = url; await im.decode();
  const c = document.createElement('canvas'); c.width = im.width; c.height = im.height;
  const x = c.getContext('2d', {willReadFrequently: true}); x.drawImage(im, 0, 0);
  return x.getImageData(0, 0, im.width, im.height);
}
const relief = (i, j) => load(`r${i}_${j}`, () => png(`3d/r${i}_${j}.png`));
const batis = (i, j) => idx.b.includes(`${i}_${j}`) ? load(`b${i}_${j}`, () => fetch(`3d/b${i}_${j}.json`).then(r => r.json())) : Promise.resolve([]);

// Altitudes (m) des n × n cellules de la fenêtre, lues dans les tuiles de relief.
async function heights(x0, y0, n) {
  const T = idx.T, out = new Float32Array(n * n), tl = {}, jobs = [];
  for (let j = Math.floor(y0 / T); j <= Math.floor((y0 + n - 1) / T); j++)
    for (let i = Math.floor(x0 / T); i <= Math.floor((x0 + n - 1) / T); i++)
      jobs.push(relief(i, j).then(d => { tl[i + '_' + j] = d; }));
  await Promise.all(jobs);
  for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) {
    const gx = x0 + x, gy = y0 + y, i = (gx / T) | 0, j = (gy / T) | 0, d = tl[i + '_' + j];
    const p = ((gy - j * T) * d.width + (gx - i * T)) * 4;
    out[y * n + x] = (d.data[p] * 256 + d.data[p + 1]) / 100;
  }
  return out;
}

// Découpe d'un contour (x, y, x, y…) par un rectangle (Sutherland–Hodgman).
function clip(r, a, b, c, d) {
  let P = []; for (let k = 0; k < r.length; k += 2) P.push([r[k], r[k + 1]]);
  const edges = [[p => p[0] >= a, (p, q) => [a, p[1] + (q[1] - p[1]) * (a - p[0]) / (q[0] - p[0])]],
    [p => p[0] <= c, (p, q) => [c, p[1] + (q[1] - p[1]) * (c - p[0]) / (q[0] - p[0])]],
    [p => p[1] >= b, (p, q) => [p[0] + (q[0] - p[0]) * (b - p[1]) / (q[1] - p[1]), b]],
    [p => p[1] <= d, (p, q) => [p[0] + (q[0] - p[0]) * (d - p[1]) / (q[1] - p[1]), d]]];
  for (const [inn, cut] of edges) {
    const Q = []; for (let i = 0; i < P.length; i++) { const p = P[i], q = P[(i + 1) % P.length];
      if (inn(q)) { if (!inn(p)) Q.push(cut(p, q)); Q.push(q); } else if (inn(p)) Q.push(cut(p, q)); }
    P = Q; if (!P.length) break;
  }
  return P.flat();
}

async function buildings(x0, y0, n) {
  const T = idx.T, all = [];
  for (let j = Math.floor(y0 / T); j <= Math.floor((y0 + n - 1) / T); j++)
    for (let i = Math.floor(x0 / T); i <= Math.floor((x0 + n - 1) / T); i++) all.push(batis(i, j));
  const a = x0 * 4, b = y0 * 4, c = (x0 + n - 1) * 4, d = (y0 + n - 1) * 4, out = [];
  for (const r of (await Promise.all(all)).flat()) {
    const e = r[3]; let all_in = true, any_in = false;
    for (let k = 0; k < e.length; k += 2) { const ok = e[k] >= a && e[k] <= c && e[k + 1] >= b && e[k + 1] <= d; all_in = all_in && ok; any_in = any_in || ok; }
    if (all_in) out.push(r);
    else if (any_in) { const cl = clip(e, a, b, c, d); if (cl.length >= 6) out.push([r[0], r[1], r[2], cl]); }
  }
  return out;
}

// Coordonnées 3D en mètres : x vers l'est, z vers le sud, y vers le haut ; origine au centre de la fenêtre.
const X = cx => (cx - win.x0 - win.n / 2 + 0.5) * 2;
const Z = cy => (cy - win.y0 - win.n / 2 + 0.5) * 2;
const Yh = h => (h - win.zref) * ex;

function terrainGeo() {
  const {n, h, st} = win, m = Math.floor((n - 1) / st) + 1, pos = new Float32Array(m * m * 3), uv = new Float32Array(m * m * 2), ix = [];
  for (let b = 0; b < m; b++) for (let a = 0; a < m; a++) {
    const x = a * st, y = b * st, v = b * m + a;
    pos[v * 3] = X(win.x0 + x); pos[v * 3 + 1] = Yh(h[y * n + x]); pos[v * 3 + 2] = Z(win.y0 + y);
    uv[v * 2] = (x + 0.5) / n; uv[v * 2 + 1] = 1 - (y + 0.5) / n;
  }
  for (let b = 0; b < m - 1; b++) for (let a = 0; a < m - 1; a++) { const v = b * m + a; ix.push(v, v + m, v + 1, v + 1, v + m, v + m + 1); }
  const g = new BufferGeometry(); g.setIndex(ix);
  g.setAttribute('position', new Float32BufferAttribute(pos, 3)); g.setAttribute('uv', new Float32BufferAttribute(uv, 2));
  g.computeVertexNormals();
  // bords du bloc, jusqu'à un socle sous le point le plus bas
  const p = [], floor = Yh(win.zmin) - 8, edge = [];
  for (let a = 0; a < m; a++) edge.push([a, 0]); for (let b = 1; b < m; b++) edge.push([m - 1, b]);
  for (let a = m - 2; a >= 0; a--) edge.push([a, m - 1]); for (let b = m - 2; b >= 0; b--) edge.push([0, b]);
  for (let k = 0; k < edge.length; k++) {
    const [a1, b1] = edge[k], [a2, b2] = edge[(k + 1) % edge.length], v1 = b1 * m + a1, v2 = b2 * m + a2;
    const P1 = [pos[v1 * 3], pos[v1 * 3 + 1], pos[v1 * 3 + 2]], P2 = [pos[v2 * 3], pos[v2 * 3 + 1], pos[v2 * 3 + 2]];
    p.push(...P1, P1[0], floor, P1[2], ...P2, ...P2, P1[0], floor, P1[2], P2[0], floor, P2[2]);
  }
  const s = new BufferGeometry(); s.setAttribute('position', new Float32BufferAttribute(p, 3)); s.computeVertexNormals();
  return [g, s];
}

const C = s => { const c = new Color(s); return [c.r, c.g, c.b]; };
const ROOF = C('#f2f3f6'), WALL = C('#d2d7de'), ROOF_HIT = C('#e05a4c'), WALL_HIT = C('#c2453a');

// Sol sous un bâtiment, sur le relief affiché : altitudes mini et maxi des cellules sous son contour.
function ground(r) {
  const {x0, y0: wy, n, h} = win; let lo = 1e9, hi = -1e9, x1 = 1e9, x2 = -1e9, y1 = 1e9, y2 = -1e9;
  const P = []; for (let k = 0; k < r.length; k += 2) { const x = r[k] / 4, y = r[k + 1] / 4; P.push(x, y);
    x1 = Math.min(x1, x); x2 = Math.max(x2, x); y1 = Math.min(y1, y); y2 = Math.max(y2, y); }
  const at = (cx, cy) => { cx = Math.min(n - 1, Math.max(0, cx - x0)); cy = Math.min(n - 1, Math.max(0, cy - wy)); const v = h[cy * n + cx]; if (v < lo) lo = v; if (v > hi) hi = v; };
  for (let k = 0; k < P.length; k += 2) at(Math.floor(P[k]), Math.floor(P[k + 1]));
  for (let cy = Math.floor(y1); cy <= Math.floor(y2); cy++) for (let cx = Math.floor(x1); cx <= Math.floor(x2); cx++) {
    const px = cx + 0.5, py = cy + 0.5; let ins = false;
    for (let i = 0, j = P.length - 2; i < P.length; j = i, i += 2)
      if ((P[i + 1] > py) !== (P[j + 1] > py) && px < (P[j] - P[i]) * (py - P[i + 1]) / (P[j + 1] - P[i + 1]) + P[i]) ins = !ins;
    if (ins) at(cx, cy);
  }
  return [lo, hi];
}

function batGeo() {
  const pos = [], ranges = [];
  for (const b of win.bats) {
    // pied au point le plus bas du sol affiché ; le toit garde au moins 60 % de la hauteur au-dessus du point le plus haut
    // (sur une pente exagérée, un bâtiment serait sinon enfoui côté amont) ; 2,5 m au moins pour rester visible
    const [id, , h10, ...rings] = b, hh = Math.max(2.5, h10 / 10), [lo, hi] = ground(rings[0]), start = pos.length / 3;
    const y0 = Yh(lo) - 0.6, y1 = Math.max(Yh(lo) + hh, Yh(hi) + 0.6 * hh);
    const pts = rings.map(r => { const a = []; for (let k = 0; k < r.length; k += 2) a.push(new Vector2(X(r[k] / 4 - 0.5), Z(r[k + 1] / 4 - 0.5))); return a; });
    for (const r of pts) for (let k = 0; k < r.length; k++) {
      const a = r[k], c = r[(k + 1) % r.length];
      pos.push(a.x, y0, a.y, c.x, y0, c.y, c.x, y1, c.y, a.x, y0, a.y, c.x, y1, c.y, a.x, y1, a.y);
    }
    const walls = pos.length / 3;
    let tri; try { tri = ShapeUtils.triangulateShape(pts[0], pts.slice(1)); } catch (e) { tri = []; }
    const flat = pts.flat();
    for (const t of tri) for (const q of t) pos.push(flat[q].x, y1, flat[q].y);
    ranges.push([id, start, walls, pos.length / 3]);
  }
  const g = new BufferGeometry(); g.setAttribute('position', new Float32BufferAttribute(pos, 3));
  g.setAttribute('color', new Float32BufferAttribute(new Float32Array(pos.length), 3)); g.computeVertexNormals();
  g.userData.ranges = ranges; return g;
}

function colorBats() {
  if (!bats) return;
  const hit = api.hitIds(), col = bats.geometry.attributes.color;
  for (const [id, a, w, e] of bats.geometry.userData.ranges) {
    const t = hit.has(id), wc = t ? WALL_HIT : WALL, rc = t ? ROOF_HIT : ROOF;
    for (let v = a; v < e; v++) { const c = v < w ? wc : rc; col.setXYZ(v, c[0], c[1], c[2]); }
  }
  col.needsUpdate = true; dirty = true;
}

// Texture du terrain : fond de carte, eau ou surfaces imperméables, sites et noms de rues, comme la carte à plat.
function paintTex() {
  const {x0, y0, n} = win, M = api.M, k = texCv.width / n, c = texCv.getContext('2d');
  c.setTransform(1, 0, 0, 1, 0, 0); c.imageSmoothingEnabled = true; c.imageSmoothingQuality = 'high';
  c.fillStyle = '#e0e5e5'; c.fillRect(0, 0, texCv.width, texCv.height);
  const q = api.FOND.width / M.W;
  c.drawImage(api.FOND, x0 * q, y0 * q, n * q, n * q, 0, 0, texCv.width, texCv.height);
  c.setTransform(k, 0, 0, k, -x0 * k, -y0 * k);
  for (const [x, y, t] of win.fond) if (t) c.drawImage(t, x, y, t.width / 2, t.height / 2);
  c.setTransform(1, 0, 0, 1, 0, 0);
  const L = api.layerW ? api.WC0 : api.IMPC;
  if (L) c.drawImage(L, x0, y0, n, n, 0, 0, texCv.width, texCv.height);
  c.setTransform(k, 0, 0, k, -x0 * k, -y0 * k);
  c.lineJoin = 'round';
  for (const q of M.sites) { c.strokeStyle = api.KINDS[q.kind][1]; c.lineWidth = 2.6 / k * 2;
    for (const r of q.rings) { c.beginPath(); for (let i = 0; i < r.length; i += 2) c[i ? 'lineTo' : 'moveTo'](r[i], r[i + 1]); c.closePath(); c.stroke(); } }
  c.setTransform(1, 0, 0, 1, 0, 0);
  const fs = Math.round(Math.max(13, 5.5 * k)), box = [], N = M.rues.noms;
  c.font = `600 ${fs}px DM,sans-serif`; c.textAlign = 'center'; c.textBaseline = 'middle';
  for (const [id, x, y, a, len] of M.rues.lab) {
    if (len < 150 || x < x0 || y < y0 || x >= x0 + n || y >= y0 + n) continue;
    const X = (x - x0) * k, Y = (y - y0) * k, t = N[id - 1][0], w = c.measureText(t).width, r = a * Math.PI / 180;
    const cw = Math.abs(Math.cos(r)) * w / 2 + Math.abs(Math.sin(r)) * fs * 0.6 + fs, ch = Math.abs(Math.sin(r)) * w / 2 + Math.abs(Math.cos(r)) * fs * 0.6 + fs;
    if (box.some(b => Math.abs(b[0] - X) < b[2] + cw && Math.abs(b[1] - Y) < b[3] + ch)) continue; box.push([X, Y, cw, ch]);
    c.save(); c.translate(X, Y); c.rotate(r); c.lineWidth = fs * 0.32; c.strokeStyle = 'rgba(255,255,255,.95)'; c.strokeText(t, 0, 0);
    c.fillStyle = '#26354a'; c.fillText(t, 0, 0); c.restore();
  }
  tex.needsUpdate = true; dirty = true;
}

function setup(el) {
  R = new WebGLRenderer({canvas: el, antialias: true, powerPreference: 'high-performance'});
  R.setPixelRatio(Math.min(devicePixelRatio || 1, 2));
  scene = new Scene(); scene.background = new Color('#e9eef3');
  cam = new PerspectiveCamera(38, 1, 5, 20000);
  scene.add(new HemisphereLight(0xffffff, 0xaeb7c2, 0.95));
  const sun = new DirectionalLight(0xffffff, 0.7); sun.position.set(-0.8, 1.6, 0.9); scene.add(sun);
  ctl = new OrbitControls(cam, el); ctl.enableDamping = true; ctl.dampingFactor = 0.12; ctl.screenSpacePanning = false;
  ctl.maxPolarAngle = Math.PI * 0.40; ctl.minDistance = 40;
  ctl.addEventListener('change', () => { dirty = true; });
  texCv = document.createElement('canvas');
  tex = new CanvasTexture(texCv); tex.colorSpace = SRGBColorSpace; tex.anisotropy = R.capabilities.getMaxAnisotropy();
  new ResizeObserver(size).observe(el.parentElement);
  // infobulle : hauteur d'eau sous le pointeur, par marche le long du rayon sur le relief
  const ray = new Raycaster(), v = new Vector2(), p = new Vector3();
  let down = null;
  el.addEventListener('pointerdown', e => { down = [e.clientX, e.clientY]; api.tipEl.style.display = 'none'; });
  el.addEventListener('pointerup', e => { if (down && Math.hypot(e.clientX - down[0], e.clientY - down[1]) < 5) tip(e); down = null; });
  el.addEventListener('pointermove', e => { if (!down && e.pointerType === 'mouse') tip(e); });
  el.addEventListener('pointerleave', () => { api.tipEl.style.display = 'none'; });
  function tip(e) {
    const r = el.getBoundingClientRect(); v.set((e.clientX - r.left) / r.width * 2 - 1, -(e.clientY - r.top) / r.height * 2 + 1);
    ray.setFromCamera(v, cam); const o = ray.ray.origin, d = ray.ray.direction, {n, h} = win;
    let hit = null;
    for (let t = 0; t < 8000; t += 1) {
      p.copy(d).multiplyScalar(t).add(o);
      const gx = Math.round(p.x / 2 + n / 2 - 0.5), gy = Math.round(p.z / 2 + n / 2 - 0.5);
      if (gx < 0 || gy < 0 || gx >= n || gy >= n) { if (hit === null && t > 50 && p.y < Yh(win.zmin) - 50) break; continue; }
      if (p.y <= Yh(h[gy * n + gx])) { hit = [win.x0 + gx, win.y0 + gy]; break; }
    }
    const tt = api.tipEl;
    if (!hit) { tt.style.display = 'none'; return; }
    const b = api.box.getBoundingClientRect();
    tt.textContent = api.tipText(hit[0], hit[1]); tt.style.display = 'block';
    tt.style.left = Math.min(e.clientX - b.left + 12, api.box.clientWidth - tt.offsetWidth - 4) + 'px'; tt.style.top = (e.clientY - b.top + 12) + 'px';
  }
}

function size() {
  if (!R) return; const el = R.domElement.parentElement, w = el.clientWidth, h = el.clientHeight;
  if (!w || !h) return; R.setSize(w, h, false); cam.aspect = w / h; cam.updateProjectionMatrix(); dirty = true;
}

function geometry() {
  for (const o of [terrain, skirt, bats]) if (o) { scene.remove(o); o.geometry.dispose(); }
  const [g, s] = terrainGeo();
  terrain = new Mesh(g, terrain ? terrain.material : new MeshLambertMaterial({map: tex}));
  skirt = new Mesh(s, skirt ? skirt.material : new MeshBasicMaterial({color: '#dde3ea', side: DoubleSide}));
  bats = new Mesh(batGeo(), bats ? bats.material : new MeshLambertMaterial({vertexColors: true, side: DoubleSide}));
  scene.add(terrain, skirt, bats); colorBats(); dirty = true;
}

function loop() {
  if (!live) return; requestAnimationFrame(loop);
  if (ctl.update()) dirty = true;
  if (dirty) { dirty = false; R.render(scene, cam); }
}

// Ouvre la vue 3D sur une fenêtre carrée de n cellules (2 m) centrée sur (cx, cy).
export async function open(a, el, cx, cy, n, onstate) {
  api = a; const job = ++busy;
  if (!R) { setup(el); idx = await fetch('3d/index.json').then(r => r.json()); }
  const M = api.M; n = Math.min(n, M.W, M.H);
  const x0 = Math.max(0, Math.min(M.W - n, Math.round(cx - n / 2))), y0 = Math.max(0, Math.min(M.H - n, Math.round(cy - n / 2)));
  onstate('Chargement du relief et des bâtiments…');
  const [h, b, fond] = await Promise.all([heights(x0, y0, n), buildings(x0, y0, n),
    Promise.all(api.tuiles(x0, y0, x0 + n, y0 + n).map(async ([x, y, t]) => [x, y, await t.prete]))]);
  if (job !== busy) return;
  let zmin = 1e9, zmax = -1e9; for (const v of h) { if (v < zmin) zmin = v; if (v > zmax) zmax = v; }
  const coarse = matchMedia('(pointer: coarse)').matches;
  win = {x0, y0, n, h, fond, bats: b, zmin, zmax, zref: (zmin + zmax) / 2, st: n > 320 && coarse ? 2 : 1};
  const px = Math.min(4096, R.capabilities.maxTextureSize, Math.round(n * (coarse ? 3 : 4)));
  texCv.width = texCv.height = px; paintTex(); geometry();
  const D = n * 2 * 1.15, ang = 0.92;
  ctl.target.set(0, 0, 0); cam.position.set(0, D * Math.cos(ang), D * Math.sin(ang)); ctl.maxDistance = n * 2 * 3;
  size(); live = true; dirty = true; loop();
  onstate(null, {km: n * 2 / 1000, bats: b.length});
}

export function refresh() { if (live && win) { paintTex(); colorBats(); } }
export function setEx(v) { ex = v; if (win) geometry(); }
export function close() { live = false; }
