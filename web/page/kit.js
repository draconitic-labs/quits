/* What both pages use: the engine, a little drawing, and saving files. */
const NS = "http://www.w3.org/2000/svg";
const wasm = (await WebAssembly.instantiateStreaming(fetch("/quits/quits.wasm"))).instance.exports;

export function call(name, input) {
  const bytes = new TextEncoder().encode(input), at = wasm.room(bytes.length);
  new Uint8Array(wasm.memory.buffer, at, bytes.length).set(bytes);
  const out = wasm[name](at, bytes.length);
  return new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, out, wasm.length()));
}

export function el(name, attrs, parent) {
  const e = document.createElementNS(NS, name);
  for (const k in attrs) e.setAttribute(k, attrs[k]);
  parent.append(e); return e;
}

const still = matchMedia("(prefers-reduced-motion: reduce)");
/* Runs `step` from 0 to 1, and stops early when `wanted` says no. */
export function tween(ms, step, wanted) {
  if (still.matches || ms <= 0) { step(1); return Promise.resolve(); }
  return new Promise(done => {
    const start = performance.now();
    const tick = t => {
      if (!wanted()) return done();
      const k = Math.min(1, (t - start) / ms); step(k);
      k < 1 ? requestAnimationFrame(tick) : done();
    };
    requestAnimationFrame(tick);
  });
}
export const ease = k => k < 0.5 ? 4 * k ** 3 : 1 - (-2 * k + 2) ** 3 / 2;
export const plural = (n, one, many) => `${n.toLocaleString("en-US")} ${n === 1 ? one : many}`;

export function save(name, body) {
  const a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([body], { type: "text/plain" })); a.download = name; a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}

/* The list travels after the #, which browsers don't send to the site. */
export async function copyLink(list, note) {
  const url = location.origin + location.pathname + "#" + encodeURIComponent(list);
  if (url.length > 30000) { note.textContent = "This list is too long for a link. Send the file."; return; }
  await navigator.clipboard.writeText(url);
  note.textContent = "Copied. The link holds the whole list, so whoever has it can read it.";
}
export function fromLink() {
  try { return decodeURIComponent(location.hash.slice(1)); } catch { return ""; }
}
