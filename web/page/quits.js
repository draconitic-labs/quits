const $ = id => document.getElementById(id);
const svg = $("map"), text = $("text"), go = $("go");
const NS = "http://www.w3.org/2000/svg", narrow = innerWidth < 700, W = narrow ? 700 : 960, H = narrow ? 820 : 640;
svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
const still = matchMedia("(prefers-reduced-motion: reduce)");

const NOTES = {
  gas: "Million rupees at June 30, 2026, from the companies’ published accounts. Each line names its report and page. The government is counted as one party. Without Pakistan Petroleum’s income tax, part of it in dispute, 188,094 cancels.",
  friends: "",
  governments: "US dollars at the end of 1990, from the World Bank’s International Debt Statistics (CC BY 4.0).",
};
const FILES = { gas: "pakistan-gas-2026.csv", governments: "governments-1990.csv" };
const FRIENDS = `owes,owed,amount
Ana,Ben,40
Ben,Cy,55
Cy,Ana,35
Cy,Dee,30
Dee,Ben,25
Eli,Ana,20
Ana,Fay,15
Fay,Eli,15
Dee,Eli,10
`;

/* ---------------------------------------------------------------- engine */
const wasm = (await WebAssembly.instantiateStreaming(fetch("/quits/quits.wasm"))).instance.exports;
function call(name, input) {
  const bytes = new TextEncoder().encode(input), at = wasm.room(bytes.length);
  new Uint8Array(wasm.memory.buffer, at, bytes.length).set(bytes);
  const out = wasm[name](at, bytes.length);
  return new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, out, wasm.length()));
}

/* The same check as `check_sound` in the Lean proof, made again here. */
function holds(r) {
  const even = r.names.map(() => 0n);
  for (const d of r.debts) {
    const drop = r.prices[d.owes] - r.prices[d.owed];
    if (d.cut < 0n || d.cut > d.amount) return false;
    if (d.cut < d.amount && drop < 1) return false;
    if (d.cut > 0n && drop > 1) return false;
    even[d.owes] += d.cut; even[d.owed] -= d.cut;
  }
  return even.every(x => x === 0n);
}

/* ---------------------------------------------------------------- state */
let ledger = "", r = null, view = null, run = 0;

function money(n, whole = false) {
  const unit = 10n ** BigInt(r.places), sign = n < 0n ? "−" : "";
  if (n < 0n) n = -n;
  if (whole && r.places && n >= 100n * unit) n = (n + unit / 2n) / unit * unit;
  const part = r.places && n % unit ? "." + (n % unit).toString().padStart(r.places, "0").replace(/0+$/, "") : "";
  return sign + (n / unit).toLocaleString("en-US") + part;
}
const plural = (n, one, many) => `${n.toLocaleString("en-US")} ${n === 1 ? one : many}`;

function solve() {
  run++;
  const got = JSON.parse(call("solve", ledger));
  $("after").hidden = true;
  if (got.error || !got.debts.length) {
    r = view = null; svg.replaceChildren(); go.disabled = true; $("say").textContent = "";
    $("sum").textContent = got.error ? got.error[0].toUpperCase() + got.error.slice(1) + "." : "";
    return;
  }
  r = got;
  const third = ledger.slice(0, 500).split("\n")[0].split(/[,\t]/)[2]?.replace(/["\r]/g, "").trim() ?? "";
  r.unit = /\d/.test(third) || /^(amount|sum|total|value|balance)?$/i.test(third) ? "" : " " + third;
  r.debts = r.debts.map(([owes, owed, amount, cut]) => ({ owes, owed, amount: BigInt(amount), cut: BigInt(cut) }));
  r.circles = r.circles.map(([amount, debts]) => ({ amount: BigInt(amount), debts }));
  r.total = r.debts.reduce((s, d) => s + d.amount, 0n);
  r.struck = r.debts.reduce((s, d) => s + d.cut, 0n);
  r.net = r.names.map(() => 0n);
  for (const d of r.debts) { r.net[d.owed] += d.amount; r.net[d.owes] -= d.amount; }
  r.holds = holds(r);
  arrange();
  go.disabled = false;
  go.textContent = r.circles.length ? "Cross out the circles" : "Show why";
  sum(0n);
  const hidden = r.names.length - view.who.length;
  $("say").textContent = `${plural(r.debts.length, "debt", "debts")} between ${plural(r.names.length, "party", "parties")}` +
    (hidden ? `, ${view.who.length} of them drawn.` : ".") + " Under each name is what it owes or is owed in all, less the other.";
}

function sum(struck) {
  const b = document.createElement("b"); b.textContent = money(r.total - struck, true);
  const parts = [b, r.unit + " owed"];
  if (struck > 0n) {
    const s = document.createElement("span"); s.className = "struck";
    const share = Number(struck * 1000n / r.total) / 10;
    s.textContent = `${money(struck, true)} crossed out` + (share ? ` (${share.toFixed(1)}%)` : "");
    parts.push(", ", s);
  }
  $("sum").replaceChildren(...parts);
}

/* ---------------------------------------------------------------- drawing */
const el = (name, attrs, parent = svg) => {
  const e = document.createElementNS(NS, name);
  for (const k in attrs) e.setAttribute(k, attrs[k]);
  parent.append(e); return e;
};

/* Up to 24 parties: those in circles first, then those with the most at stake. */
function arrange() {
  const size = r.names.map(() => 0), ringed = r.names.map(() => 0);
  for (const d of r.debts) {
    size[d.owes] += Number(d.amount); size[d.owed] += Number(d.amount);
    ringed[d.owes] += Number(d.cut); ringed[d.owed] += Number(d.cut);
  }
  const who = r.names.map((_, i) => i).sort((a, b) => ringed[b] - ringed[a] || size[b] - size[a]).slice(0, 24);
  const slot = new Map(who.map((p, i) => [p, i]));
  const lines = new Map();
  r.debts.forEach((d, i) => {
    if (!slot.has(d.owes) || !slot.has(d.owed) || d.owes === d.owed) return;
    const key = d.owes + ">" + d.owed;
    if (!lines.has(key)) lines.set(key, { a: slot.get(d.owes), b: slot.get(d.owed), now: 0, of: [] });
    const l = lines.get(key); l.now += Number(d.amount); l.of.push(i);
  });
  view = { who, lines: [...lines.values()], most: 1 };
  view.most = Math.max(1, ...view.lines.map(l => l.now));
  view.line = new Map(view.lines.flatMap(l => l.of.map(i => [i, l])));
  view.at = ring(); view.steps = 0;
  build(); place(view.at);
}

/* Around an ellipse, in the order that keeps large debts short. */
function ring() {
  const n = view.who.length, order = [...Array(n).keys()];
  const spot = k => [Math.cos(2 * Math.PI * k / n - Math.PI / 2), Math.sin(2 * Math.PI * k / n - Math.PI / 2)];
  const spots = order.map(spot), pos = order.slice();
  const cost = () => view.lines.reduce((s, l) => {
    const p = spots[pos[l.a]], q = spots[pos[l.b]];
    return s + Math.sqrt(l.now / view.most + 0.02) * Math.hypot(p[0] - q[0], p[1] - q[1]);
  }, 0);
  for (let best = cost(), again = true, turns = 0; again && turns < 12; turns++) {
    again = false;
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      [pos[i], pos[j]] = [pos[j], pos[i]];
      const c = cost();
      if (c < best - 1e-9) { best = c; again = true; } else [pos[i], pos[j]] = [pos[j], pos[i]];
    }
  }
  return pos.map(k => ({ x: W / 2 + spots[k][0] * (W / 2 - (narrow ? 105 : 130)), y: H / 2 - 4 + spots[k][1] * (H / 2 - 62) }));
}

/* One row for each price, the highest at the top. */
function stairs() {
  const price = view.who.map(p => r.prices[p]), rows = [...new Set(price)].sort((a, b) => b - a);
  const at = view.who.map(() => ({ x: W / 2, y: 0 }));
  const members = rows.map(v => price.flatMap((p, i) => p === v ? [i] : []));
  const spread = (list, row) => list.forEach((i, k) => {
    at[i] = { x: 80 + (W - 160) * (k + 0.5) / list.length, y: rows.length === 1 ? H / 2 : 56 + (H - 150) * row / (rows.length - 1) };
  });
  members.forEach(spread);
  for (let turn = 0; turn < 8; turn++) members.forEach((list, row) => {
    const pull = new Map(list.map(i => {
      const near = view.lines.filter(l => l.left > 0 && (l.a === i || l.b === i)).map(l => at[l.a === i ? l.b : l.a].x);
      return [i, near.length ? near.reduce((s, x) => s + x, 0) / near.length : W / 2];
    }));
    list.sort((a, b) => pull.get(a) - pull.get(b)); spread(list, row);
  });
  // In a crowded row every second name goes below its circle.
  const low = new Set(members.flatMap(list => (W - 160) / list.length < 200 && list.length > 2 ? list.filter((_, k) => k % 2) : []));
  return { at, low, rows: rows.length };
}

function build() {
  svg.replaceChildren();
  view.under = el("g", {});
  const lines = el("g", {}), people = el("g", {});
  for (const l of view.lines) {
    l.left = Number(l.of.reduce((s, i) => s + r.debts[i].amount - r.debts[i].cut, 0n));
    l.path = el("path", { class: "debt" }, lines); l.head = el("path", { class: "head" }, lines);
  }
  view.people = view.who.map((p, i) => {
    const g = el("g", { class: "who" }, people);
    el("title", {}, g).textContent = r.names[p];
    el("circle", { r: 8 }, g);
    const name = r.names[p], t = el("text", { "text-anchor": "middle", y: -17 }, g);
    t.textContent = name.length > 22 ? name.slice(0, 21) + "…" : name;
    const net = el("text", { class: "net", "text-anchor": "middle", y: narrow ? 32 : 27 }, g), n = r.net[p];
    net.textContent = n === 0n ? "even" : n < 0n ? `owes ${money(-n, true)}` : `is owed ${money(n, true)}`;
    g.addEventListener("pointerdown", e => draw(e, i));
    return g;
  });
}

function place(at) {
  view.at = at;
  view.people.forEach((g, i) => g.setAttribute("transform", `translate(${at[i].x.toFixed(1)} ${at[i].y.toFixed(1)})`));
  for (const l of view.lines) stroke(l);
}

/* Width follows the amount. Each arrow bends to its own side, so a pair of debts shows as two. */
function stroke(l) {
  const p = view.at[l.a], q = view.at[l.b], gone = l.now <= view.most * 1e-9;
  l.path.style.display = l.head.style.display = gone ? "none" : "";
  if (gone) return;
  const width = Math.max(1.2, 16 * l.now / view.most), size = 7 + width * 0.75;
  const dx = q.x - p.x, dy = q.y - p.y, len = Math.hypot(dx, dy) || 1;
  const cx = (p.x + q.x) / 2 - dy * 0.13, cy = (p.y + q.y) / 2 + dx * 0.13;
  const ex = q.x - cx, ey = q.y - cy, el_ = Math.hypot(ex, ey) || 1, ux = ex / el_, uy = ey / el_;
  const tip = [q.x - ux * 11, q.y - uy * 11], neck = [tip[0] - ux * size * 1.3, tip[1] - uy * size * 1.3];
  const f = v => v.toFixed(1);
  l.path.setAttribute("d", `M${f(p.x)} ${f(p.y)}Q${f(cx)} ${f(cy)} ${f(neck[0])} ${f(neck[1])}`);
  l.path.setAttribute("stroke-width", f(width));
  l.head.setAttribute("d", `M${f(tip[0])} ${f(tip[1])}L${f(neck[0] - uy * size * 0.7)} ${f(neck[1] + ux * size * 0.7)}L${f(neck[0] + uy * size * 0.7)} ${f(neck[1] - ux * size * 0.7)}Z`);
}

const names = c => [r.names[r.debts[c.debts[0]].owes], ...c.debts.map(i => r.names[r.debts[i].owed])].join(" → ");
function light(c) {
  const on = new Set(c ? c.debts.map(i => view.line.get(i)) : []);
  for (const l of view.lines) for (const e of [l.path, l.head]) {
    e.classList.toggle("on", on.has(l)); e.classList.toggle("off", !!c && !on.has(l));
  }
}

/* ---------------------------------------------------------------- the show */
function tween(ms, step, mine) {
  if (still.matches || ms <= 0) { step(1); return Promise.resolve(); }
  return new Promise(done => {
    const start = performance.now();
    const tick = t => {
      if (mine !== run) return done();
      const k = Math.min(1, (t - start) / ms); step(k);
      k < 1 ? requestAnimationFrame(tick) : done();
    };
    requestAnimationFrame(tick);
  });
}

async function play() {
  const mine = ++run;
  go.disabled = true; $("after").hidden = true;
  let struck = 0n;
  const shown = r.circles.slice(0, 40), each = Math.max(180, Math.min(1100, 9000 / Math.max(1, shown.length)));
  for (const c of shown) {
    if (mine !== run) return;
    light(c); $("say").textContent = `${money(c.amount, true)} goes round: ${names(c)}`;
    const lines = c.debts.map(i => view.line.get(i)), was = new Map(lines.map(l => [l, l && l.now])), drop = Number(c.amount);
    const gain = c.amount * BigInt(c.debts.length);
    await tween(each * 0.35, () => {}, mine);
    await tween(each * 0.65, k => {
      for (const [l, w] of was) if (l) { l.now = w - drop * k; stroke(l); }
      sum(struck + gain * BigInt(Math.round(k * 1000)) / 1000n);
    }, mine);
    if (mine !== run) return;
    struck += gain;
  }
  for (const l of view.lines) l.now = l.left;
  light(null); sum(r.struck);
  const from = view.at, to = stairs();
  for (let i = 0; i < to.rows; i++) {
    const y = to.rows === 1 ? H / 2 : 56 + (H - 150) * i / (to.rows - 1);
    el("line", { class: "step", x1: 24, x2: W - 24, y1: y, y2: y }, view.under);
  }
  for (const i of to.low) {
    const [name, net] = view.people[i].querySelectorAll("text");
    name.setAttribute("y", narrow ? 56 : 46); net.setAttribute("y", narrow ? 80 : 65);
  }
  await tween(1300, k => {
    const s = k < 0.5 ? 4 * k ** 3 : 1 - (-2 * k + 2) ** 3 / 2;
    place(from.map((p, i) => ({ x: p.x + (to.at[i].x - p.x) * s, y: p.y + (to.at[i].y - p.y) * s })));
  }, mine);
  if (mine !== run) return;
  $("say").textContent = !r.holds ? "The check failed, so this plan may not be the best one."
    : r.circles.length ? "Every debt that’s left goes down at least one step, so no circle is left. Everyone owes or is owed the same as before, and no other plan crosses out more."
    : "Every debt goes down at least one step, so nobody can walk along them in a circle. Nothing cancels.";
  finish();
  go.textContent = "Start again"; go.disabled = false;
}

function finish() {
  $("after").hidden = false;
  $("list-h").textContent = r.circles.length ? plural(r.circles.length, "circle", "circles") : "No circles";
  $("circles").replaceChildren(...r.circles.slice(0, 200).map(c => {
    const li = document.createElement("li"), b = document.createElement("b"), s = document.createElement("span");
    b.textContent = money(c.amount); s.textContent = names(c); li.append(b, s);
    return li;
  }));
}

go.addEventListener("click", () => {
  if (go.textContent === "Start again") solve(); else play();
});

/* ---------------------------------------------------------------- the ledger */
function use(input, note, name = "") {
  ledger = input;
  const big = input.length > 400000;
  text.value = big ? "" : input; text.placeholder = big ? `${name} is open.` : "";
  $("note").textContent = note; text.scrollTop = text.scrollLeft = 0;
  solve();
}
let wait;
text.addEventListener("input", () => {
  clearTimeout(wait); $("note").textContent = "";
  wait = setTimeout(() => { ledger = text.value; solve(); }, 350);
});
const example = async id => use(FILES[id] ? await (await fetch("/quits/" + FILES[id])).text() : FRIENDS, NOTES[id]);
$("example").addEventListener("change", e => example(e.target.value));
$("file").addEventListener("change", async e => {
  const f = e.target.files[0];
  if (f) use(await f.text(), "The file stays on your computer.", f.name);
  e.target.value = "";
});

/* Drag from one name to another to add a debt. */
function draw(e, a) {
  if (view.under.childElementCount || ledger.length > 400000) return;
  e.preventDefault(); svg.setPointerCapture(e.pointerId);
  const line = el("line", { class: "new", x1: view.at[a].x, y1: view.at[a].y, x2: view.at[a].x, y2: view.at[a].y });
  const near = ev => {
    const m = new DOMPoint(ev.clientX, ev.clientY).matrixTransform(svg.getScreenCTM().inverse());
    line.setAttribute("x2", m.x); line.setAttribute("y2", m.y);
    const d = view.at.map(p => Math.hypot(p.x - m.x, p.y - m.y)), b = d.indexOf(Math.min(...d));
    return b !== a && d[b] < 45 ? b : -1;
  };
  const move = ev => { const b = near(ev); view.people.forEach((g, i) => g.classList.toggle("on", i === b)); };
  const up = ev => {
    svg.removeEventListener("pointermove", move); svg.removeEventListener("pointerup", up); svg.removeEventListener("pointercancel", up);
    const b = ev.type === "pointerup" ? near(ev) : -1;
    line.remove(); view.people.forEach(g => g.classList.remove("on"));
    if (b < 0) return;
    const q = s => /[",]/.test(s) ? `"${s.replaceAll('"', '""')}"` : s;
    const row = `${q(r.names[view.who[a]])},${q(r.names[view.who[b]])},`;
    const base = text.value.replace(/\n*$/, "\n");
    text.value = base + row + "100\n"; ledger = text.value; solve();
    text.focus(); text.setSelectionRange(base.length + row.length, base.length + row.length + 3); text.scrollTop = text.scrollHeight;
  };
  svg.addEventListener("pointermove", move); svg.addEventListener("pointerup", up); svg.addEventListener("pointercancel", up);
}

function save(name, body) {
  const a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([body], { type: "text/plain" })); a.download = name; a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}
$("left").addEventListener("click", () => {
  const q = s => /[",]/.test(s) ? `"${s.replaceAll('"', '""')}"` : s, unit = 10n ** BigInt(r.places);
  const plain = n => `${n / unit}${r.places ? "." + (n % unit).toString().padStart(r.places, "0") : ""}`;
  save("left.csv", "owes,owed,amount\n" + r.debts.filter(d => d.cut < d.amount)
    .map(d => `${q(r.names[d.owes])},${q(r.names[d.owed])},${plain(d.amount - d.cut)}\n`).join(""));
});
$("proof").addEventListener("click", () => save("proof.txt", call("proof", ledger)));

await example("gas");
