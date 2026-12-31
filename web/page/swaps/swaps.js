import { call, ease, el, plural, save, tween } from "/quits/kit.js";

const $ = id => document.getElementById(id);
const svg = $("map"), text = $("text"), go = $("go");
const narrow = innerWidth < 700, W = narrow ? 540 : 960, H = narrow ? 860 : 640, MOST = 40;

const EXAMPLES = {
  shifts: `who,has,would take
Ana,Monday early,Tuesday late; Friday early
Ben,Tuesday late,Wednesday early
Cy,Wednesday early,Monday early; Friday early
Dee,Monday late,Thursday early
Eli,Thursday early,Saturday late
Fay,Friday early,Monday late; Sunday late
Gus,Saturday late,Sunday early; Friday early
Hal,Sunday early,Monday late
Ida,Tuesday early,Thursday late
Jo,Thursday late,Tuesday early; Friday late
Kit,Friday late,Wednesday late
Lea,Wednesday late,Sunday late; Tuesday early
Max,Sunday late,Friday late
Nia,Saturday early,Monday early; Tuesday late
`,
  games: `(Ana) AZUL : WINGSPAN ROOT
(Ben) WINGSPAN : CATAN ROOT
(Cy) ROOT : AZUL
(Dee) CATAN : EVERDELL WINGSPAN
(Eli) EVERDELL : ROOT CASCADIA
(Fay) CASCADIA : CATAN
(Gus) CARCASSONNE : ROOT
`,
  sections: `student,has,would take
Amir,Mon 9:00,Tue 13:00; Wed 11:00
Bea,Tue 13:00,Thu 15:00
Caro,Thu 15:00,Mon 9:00
Dov,Mon 9:00,Wed 11:00
Ema,Wed 11:00,Thu 15:00; Tue 13:00
Finn,Tue 13:00,Mon 9:00
Gia,Wed 11:00,Mon 9:00
Hugo,Thu 15:00,Tue 13:00
`,
};

let list = "", r = null, view = null, run = 0;

function solve() {
  run++;
  const got = JSON.parse(call("swap", list));
  $("after").hidden = true;
  svg.replaceChildren(); go.disabled = true; $("say").textContent = "";
  if (got.error || !got.items.length) {
    r = view = null;
    $("sum").textContent = got.error ? got.error[0].toUpperCase() + got.error.slice(1) + "." : "";
    return;
  }
  r = got;
  r.real = r.items.map(([, thing]) => !thing.startsWith("%"));
  r.moved = r.circles.flat().length;
  /* Who could swap with one other person, each getting something from their list. */
  const want = new Set(r.wishes.map(([i, j]) => i + ">" + j));
  r.pairs = new Set(r.wishes.filter(([i, j]) => want.has(j + ">" + i)).map(([i]) => i)).size;
  r.plain = r.real.every(Boolean);
  const n = r.real.filter(Boolean).length;
  $("sum").replaceChildren(bold(plural(n, "thing", "things")), " offered");
  $("say").textContent = r.unknown.length
    ? `Nobody offers ${r.unknown.slice(0, 6).join(", ")}${r.unknown.length > 6 ? ` and ${r.unknown.length - 6} more` : ""}.`
    : "An arrow shows who would take the thing.";
  go.disabled = false; go.textContent = "Find the swaps";
  draw();
}
const bold = t => { const b = document.createElement("b"); b.textContent = t; return b; };
const owner = i => r.items[i][0] || r.items[i][1];

/* Whole circles first, up to 40 people. A trade with a larger circle is only listed. */
function draw() {
  const who = [], rings = [];
  for (const c of r.circles) if (who.length + c.length <= MOST) { rings.push(c); who.push(...c); }
  const moved = new Set(r.circles.flat());
  const kept = r.items.map((_, i) => i).filter(i => r.real[i] && !moved.has(i)).slice(0, MOST - who.length);
  who.push(...kept);
  svg.style.display = r.circles.length && !rings.length ? "none" : "";
  who.sort((a, b) => a - b);
  view = { who, rings, kept, spot: new Map(who.map((i, k) => [i, k])) };
  const n = who.length, big = Math.max(1, n / (narrow ? 11 : 18));
  view.from = { big, at: who.map((_, k) => {
    const a = 2 * Math.PI * k / n - Math.PI / 2;
    return { x: big * (W / 2 + Math.cos(a) * (W / 2 - 100)), y: big * (H / 2 - 4 + Math.sin(a) * (H / 2 - 62)) };
  }) };
  view.to = settle();
  const lines = el("g", {}, svg), people = el("g", {}, svg);
  view.lines = r.wishes.filter(([i, j]) => view.spot.has(i) && view.spot.has(j)).map(([i, j, k, yes]) => ({
    a: view.spot.get(j), b: view.spot.get(i), yes,
    path: el("path", { class: "wish" + (k ? " later" : "") }, lines), head: el("path", { class: "tip" + (k ? " later" : "") }, lines),
  }));
  view.people = who.map(i => {
    const g = el("g", { class: "who" }, people), [name, thing] = r.items[i];
    el("title", {}, g).textContent = name ? `${name}: ${thing}` : thing;
    el("circle", { r: 8 }, g);
    const short = s => s.length > 20 ? s.slice(0, 19) + "…" : s;
    el("text", {}, g).textContent = short(name || thing);
    if (name) el("text", { class: "net" }, g).textContent = short(thing);
    label(g, "");
    return g;
  });
  place(view.from.at, view.from.big);
}

/* Names go outside the ring they stand on, or above and below the dot. */
function label(g, side) {
  const [name, thing] = g.querySelectorAll("text"), line = narrow ? 24 : 19;
  const set = (t, x, y) => t && (t.setAttribute("x", x), t.setAttribute("y", y),
    t.setAttribute("text-anchor", side === "left" ? "end" : side === "right" ? "start" : "middle"));
  if (side === "left" || side === "right") {
    const x = side === "left" ? -18 : 18;
    set(name, x, thing ? -3 : 5); set(thing, x, line - 3);
  } else if (side === "top") { set(name, 0, thing ? -17 - line : -17); set(thing, 0, -17); }
  else if (side === "bottom") { set(name, 0, line + 9); set(thing, 0, 2 * line + 9); }
  else { set(name, 0, -17); set(thing, 0, narrow ? 32 : 27); }
}

/* Each circle on its own ring, in rows, with whoever keeps their thing in the last row. */
function settle() {
  const at = view.who.map(() => ({ x: 0, y: 0 })), side = view.who.map(() => ""), gap = narrow ? 145 : 118;
  const boxes = view.rings.map(c => {
    const far = c.length === 2 ? 48 : Math.max(58, 66 * c.length / (2 * Math.PI));
    return { c, far, w: 2 * far + 2 * gap, h: (c.length === 2 ? 0 : 2 * far) + (narrow ? 150 : 110) };
  });
  for (let big = 0.6; ; big *= 1.04) {
    const rows = [];
    for (const b of boxes) {
      const row = rows.at(-1);
      if (row && row.w + b.w <= W * big) { row.of.push(b); row.w += b.w; row.h = Math.max(row.h, b.h); }
      else rows.push({ of: [b], w: b.w, h: b.h });
    }
    const each = Math.max(1, Math.floor(W * big / gap)), last = Math.ceil(view.kept.length / each);
    const tall = rows.reduce((s, q) => s + q.h, 0) + last * 84;
    if ((tall > H * big || rows.some(q => q.w > W * big)) && big < 8) continue;
    let y = (H * big - tall) / 2;
    for (const q of rows) {
      let x = (W * big - q.w) / 2;
      for (const b of q.of) {
        b.c.forEach((i, k) => {
          /* Things go clockwise: the owner of each one gets the next, so the next stands before. */
          const a = (b.c.length === 2 ? Math.PI : -Math.PI / 2) - 2 * Math.PI * k / b.c.length, c = Math.cos(a), s = Math.sin(a);
          side[view.spot.get(i)] = Math.abs(c) > 0.25 ? (c < 0 ? "left" : "right") : s < 0 ? "top" : "bottom";
          at[view.spot.get(i)] = { x: x + b.w / 2 + Math.cos(a) * b.far, y: y + q.h / 2 + (b.c.length === 2 ? 0 : Math.sin(a) * b.far) };
        });
        x += b.w;
      }
      y += q.h;
    }
    view.kept.forEach((i, k) => {
      const row = Math.floor(k / each), here = Math.min(each, view.kept.length - row * each);
      at[view.spot.get(i)] = { x: W * big / 2 + (k % each - (here - 1) / 2) * gap, y: y + 42 + row * 84 };
    });
    return { at, big, side };
  }
}

function place(at, big) {
  svg.setAttribute("viewBox", `0 0 ${(W * big).toFixed(1)} ${(H * big).toFixed(1)}`);
  view.people.forEach((g, k) => g.setAttribute("transform", `translate(${at[k].x.toFixed(1)} ${at[k].y.toFixed(1)})`));
  for (const l of view.lines) {
    const p = at[l.a], q = at[l.b], dx = q.x - p.x, dy = q.y - p.y, size = l.yes ? 11 : 8;
    const cx = (p.x + q.x) / 2 + dy * 0.16, cy = (p.y + q.y) / 2 - dx * 0.16;
    const len = Math.hypot(q.x - cx, q.y - cy) || 1, ux = (q.x - cx) / len, uy = (q.y - cy) / len;
    const tip = [q.x - ux * 12, q.y - uy * 12], neck = [tip[0] - ux * size * 1.3, tip[1] - uy * size * 1.3], f = v => v.toFixed(1);
    l.path.setAttribute("d", `M${f(p.x)} ${f(p.y)}Q${f(cx)} ${f(cy)} ${f(neck[0])} ${f(neck[1])}`);
    l.head.setAttribute("d", `M${f(tip[0])} ${f(tip[1])}L${f(neck[0] - uy * size * 0.7)} ${f(neck[1] + ux * size * 0.7)}L${f(neck[0] + uy * size * 0.7)} ${f(neck[1] - ux * size * 0.7)}Z`);
  }
}

async function play() {
  const mine = ++run, wanted = () => mine === run;
  go.disabled = true;
  svg.classList.add("found");
  for (const l of view.lines) for (const e of [l.path, l.head]) e.classList.toggle("yes", !!l.yes);
  const { from, to } = view;
  await tween(700, () => {}, wanted);
  if (!wanted()) return;
  view.people.forEach((g, i) => label(g, to.side[i]));
  await tween(1300, k => {
    const s = ease(k), mix = (a, b) => a + (b - a) * s;
    place(from.at.map((p, i) => ({ x: mix(p.x, to.at[i].x), y: mix(p.y, to.at[i].y) })), mix(from.big, to.big));
  }, wanted);
  if (!wanted()) return;
  const n = r.real.filter(Boolean).length;
  $("sum").replaceChildren(bold(`${r.moved.toLocaleString("en-US")} of ${n.toLocaleString("en-US")}`), r.moved === 1 ? " changes hands" : " change hands");
  const pairs = !r.plain ? "" : r.pairs === 0 ? " No two of them could have swapped directly."
    : r.pairs < r.moved ? ` Only ${r.pairs} had anyone to swap with directly.` : "";
  $("say").textContent = !r.sure ? "The check failed, so there may be a better plan."
    : r.moved ? `Everyone in a circle gets something from their list, and no other plan moves more.${pairs}`
    : "Nothing can move, because nobody can walk along the arrows and come back to where they began.";
  $("after").hidden = !r.moved;
  $("circles").replaceChildren(...r.circles.slice(0, 200).map(c => {
    const li = document.createElement("li"), s = document.createElement("span");
    s.append(...moves(c).map(t => { const p = document.createElement("span"); p.textContent = t; return p; }));
    li.append(bold(plural(c.length, "person", "people")), s);
    return li;
  }));
  go.textContent = "Start again"; go.disabled = false;
}

/* The owner of each thing gets the next one, so they give theirs to the owner before. */
const moves = c => c.map((i, k) => {
  const to = c[(k + c.length - 1) % c.length], next = c[(k + 1) % c.length];
  return r.items[i][0] ? `${owner(i)} gives ${r.items[i][1]} to ${owner(to)} and gets ${r.items[next][1]}.`
    : `${r.items[i][1]} is swapped for ${r.items[next][1]}.`;
});

go.addEventListener("click", () => {
  svg.classList.remove("found");
  if (go.textContent === "Start again") solve(); else play();
});

function use(input, note = "") {
  list = input; svg.classList.remove("found");
  text.value = input; $("note").textContent = note; text.scrollTop = text.scrollLeft = 0;
  solve();
}
let wait;
text.addEventListener("input", () => {
  clearTimeout(wait); $("note").textContent = "";
  wait = setTimeout(() => { list = text.value; svg.classList.remove("found"); solve(); }, 350);
});
$("example").addEventListener("change", e => use(EXAMPLES[e.target.value]));
$("file").addEventListener("change", async e => {
  const f = e.target.files[0];
  if (f) use(await f.text(), "The file stays on your computer.");
  e.target.value = "";
});

/* The list travels after the #, which browsers don't send to the site. */
$("link").addEventListener("click", async () => {
  const url = location.origin + location.pathname + "#" + encodeURIComponent(list);
  if (url.length > 30000) { $("note").textContent = "This list is too long for a link. Send the file."; return; }
  await navigator.clipboard.writeText(url);
  $("note").textContent = "Copied. The link holds the whole list, so whoever has it can read it.";
});
$("copy").addEventListener("click", async () => {
  await navigator.clipboard.writeText(r.circles.map(c => moves(c).join("\n")).join("\n\n") + "\n");
  $("copy").textContent = "Copied"; setTimeout(() => { $("copy").textContent = "Copy"; }, 1500);
});
$("proof").addEventListener("click", () => save("proof.txt", call("swap_proof", list)));

function start() {
  let given = "";
  try { given = decodeURIComponent(location.hash.slice(1)); } catch { /* not one of our links */ }
  use(given.includes(",") || given.includes("(") ? given : EXAMPLES.shifts);
}
addEventListener("hashchange", start);
start();
