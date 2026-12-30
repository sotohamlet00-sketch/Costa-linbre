// sw.js — guarda el juego para que abra sin Internet después de la primera vez.
const CACHE = "costa-libre-v1";
const THREE = "https://cdn.jsdelivr.net/npm/three@0.160.1/build/three.min.js";
const CORE = ["./", "index.html", "t.js", "manifest.webmanifest", "icon-192.png", "icon-512.png"];
self.addEventListener("install", e => {
  e.waitUntil(caches.open(CACHE).then(c => Promise.all([
    c.addAll(CORE),
    fetch(THREE).then(r => r.ok ? c.put(THREE, r) : null).catch(() => null)
  ])).then(() => self.skipWaiting()));
});
self.addEventListener("activate", e => {
  e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k !== CACHE).map(k => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener("fetch", e => {
  const r = e.request;
  if (r.method !== "GET") return;
  if (r.url === THREE) { // Three.js: primero lo guardado
    e.respondWith(caches.match(THREE).then(hit => hit || fetch(r).then(res => { const c = res.clone(); caches.open(CACHE).then(k => k.put(THREE, c)); return res; })));
    return;
  }
  if (new URL(r.url).origin !== self.location.origin) return;
  // Archivos del juego: primero la red (para recibir actualizaciones) y, sin Internet, lo guardado.
  e.respondWith(fetch(r).then(res => { const c = res.clone(); caches.open(CACHE).then(k => k.put(r, c)); return res; })
    .catch(() => caches.match(r, { ignoreSearch: true }).then(hit => hit || caches.match("index.html"))));
});
