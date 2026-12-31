//! Reading debts and wishes, and writing proofs.

use crate::{circles, clear, Debt, Plan};
use std::collections::HashMap;
use std::fmt::Write;

/// Debts with the names of the parties. Amounts are whole numbers of the smallest unit in the file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ledger {
    pub names: Vec<String>,
    pub debts: Vec<Debt>,
    /// How many digits after the point the amounts have.
    pub places: u32,
}

impl Ledger {
    /// Write an amount the way the file does.
    pub fn show(&self, amount: u128) -> String {
        let unit = 10u128.pow(self.places);
        let whole = (amount / unit).to_string();
        let mut out = String::new();
        for (i, c) in whole.chars().enumerate() {
            if i > 0 && (whole.len() - i).is_multiple_of(3) {
                out.push(',');
            }
            out.push(c);
        }
        if self.places > 0 {
            let _ = write!(out, ".{:0width$}", amount % unit, width = self.places as usize);
        }
        out
    }
}

/// Split one line of a CSV or TSV file. Fields may be quoted.
fn fields(line: &str) -> Vec<String> {
    let mark = if line.contains('\t') { '\t' } else { ',' };
    let (mut out, mut field, mut quoted) = (Vec::new(), String::new(), false);
    let mut chars = line.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' if quoted && chars.peek() == Some(&'"') => {
                field.push('"');
                chars.next();
            }
            '"' if quoted || field.trim().is_empty() => quoted = !quoted,
            c if c == mark && !quoted => out.push(std::mem::take(&mut field).trim().to_string()),
            c => field.push(c),
        }
    }
    out.push(field.trim().to_string());
    out
}

/// Whole part and digits after the point. Currency signs, spaces and thousands commas are dropped.
fn number(s: &str) -> Option<(String, String)> {
    let s: String = s
        .chars()
        .filter(|c| !matches!(c, ',' | '_' | ' ' | '$' | '€' | '£' | '¥' | '₹'))
        .collect();
    let (whole, part) = s.split_once('.').unwrap_or((&s, ""));
    let digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    (digits(whole) && digits(part) && !(whole.is_empty() && part.is_empty()))
        .then(|| (whole.to_string(), part.trim_end_matches('0').to_string()))
}

/// Read debts, one on each line: who owes, who is owed, and how much.
///
/// A first line without a number is taken as headings. Lines that start with `#` are skipped.
pub fn debts(text: &str) -> Result<Ledger, String> {
    let mut rows = Vec::new();
    let mut first = true;
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_start_matches('\u{feff}');
        if line.trim().is_empty() || line.trim_start().starts_with('#') {
            continue;
        }
        let f = fields(line);
        let amount = f.get(2).and_then(|s| number(s));
        match amount {
            Some(n) if f.len() >= 3 && !f[0].is_empty() && !f[1].is_empty() => {
                rows.push((f[0].clone(), f[1].clone(), n, i + 1));
            }
            _ if first => {}
            _ => {
                return Err(format!(
                    "line {}: expected who owes, who is owed and an amount, separated by commas",
                    i + 1
                ));
            }
        }
        first = false;
    }
    let places = rows.iter().map(|r| r.2.1.len()).max().unwrap_or(0);
    let mut led = Ledger { places: places as u32, ..Ledger::default() };
    let mut ids = HashMap::new();
    for (a, b, (whole, part), line) in rows {
        let amount: u64 = format!("{whole}{part:0<places$}")
            .parse()
            .map_err(|_| format!("line {line}: the amount is too large"))?;
        let mut id = |name: String| {
            *ids.entry(name.clone()).or_insert_with(|| {
                led.names.push(name);
                led.names.len() - 1
            })
        };
        let (owes, owed) = (id(a), id(b));
        led.debts.push(Debt::new(owes, owed, amount));
    }
    totals(&led.debts, led.names.len())?;
    Ok(led)
}

fn totals(debts: &[Debt], parties: usize) -> Result<(), String> {
    let mut sums = vec![0u128; 2 * parties];
    for d in debts {
        sums[2 * d.owes] += d.amount as u128;
        sums[2 * d.owed + 1] += d.amount as u128;
    }
    match sums.iter().all(|&s| s <= u64::MAX as u128) {
        true => Ok(()),
        false => Err("the amounts are too large to add up".into()),
    }
}

/// Items, and which of them the owner of each would take for it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Wishes {
    /// Owner and item. A name that starts with `%` stands for a choice, and isn't an item.
    pub items: Vec<(String, String)>,
    /// `(i, j, k)`: the owner of `i` would take `j` for it, after `k` other wishes in the list.
    pub wishes: Vec<(usize, usize, u32)>,
    /// Things people would take that nobody has offered.
    pub unknown: Vec<String>,
}

impl Wishes {
    /// Keep the first of two wishes for the same thing.
    fn tidy(&mut self) {
        self.wishes.sort_unstable();
        self.wishes.dedup_by_key(|w| (w.0, w.1));
    }

    /// The debts that stand for these wishes, as in the Lean proof: item `i` has the parties `2i`
    /// and `2i + 1`, with the debt between them first in the list.
    ///
    /// One more item that changes hands is worth more than everybody getting their first choice, so
    /// the order of a list only decides between plans that move the same number of items.
    pub fn debts(&self) -> Vec<Debt> {
        let mut last = vec![0u32; self.items.len()];
        for &(i, _, k) in &self.wishes {
            last[i] = last[i].max(k);
        }
        let all: u64 = last.iter().map(|&k| k as u64).sum();
        // Too many wishes to weigh: count items only.
        let (worth, by) = i32::try_from(all + 1).map_or((1, 0), |w| (w, 1));
        let items = self.items.iter().enumerate().map(|(i, (_, name))| Debt {
            weight: if name.starts_with('%') { 0 } else { worth },
            ..Debt::new(2 * i, 2 * i + 1, 1)
        });
        let wishes = self.wishes.iter().map(move |&(i, j, k)| Debt {
            weight: -(k as i32 * by),
            ..Debt::new(2 * i + 1, 2 * j, 1)
        });
        items.chain(wishes).collect()
    }

    /// The plan that moves the most items, and its circles. The owner of each item in a circle gets
    /// the next one.
    pub fn plan(&self, debts: &[Debt]) -> (Plan, Vec<Vec<usize>>) {
        let n = 2 * self.items.len();
        let plan = clear(n, debts);
        let item = |&d: &usize| d < self.items.len() && !self.items[d].1.starts_with('%');
        let rings = circles(n, debts, &plan.cut)
            .iter()
            .map(|c| c.debts.iter().copied().filter(item).collect::<Vec<_>>())
            .filter(|c| !c.is_empty())
            .collect();
        (plan, rings)
    }
}

/// Read swaps. The file is either a table with the columns who, what they have and what they would
/// take, or a want list in the form math trades use: `(owner) ITEM : WISH WISH WISH`.
pub fn swaps(text: &str) -> Result<Wishes, String> {
    let first = text
        .lines()
        .map(|l| l.trim_start_matches('\u{feff}').trim())
        .find(|l| !l.is_empty() && !l.starts_with('#'));
    match first {
        Some(l) if !l.starts_with(['(', '!']) && fields(l).len() >= 3 => offers(text),
        _ => wishes(text),
    }
}

/// Read a table of swaps: who, what they have, and what they would take, with `;` or `|` between
/// the things in the last column. Several people may have the same thing. A first line that starts
/// with "who", "name" or "person" is taken as headings.
fn offers(text: &str) -> Result<Wishes, String> {
    let mut rows = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_start_matches('\u{feff}');
        if line.trim().is_empty() || line.trim_start().starts_with('#') {
            continue;
        }
        let f = fields(line);
        if f.len() < 3 || f[1].is_empty() {
            return Err(format!(
                "line {}: expected who, what they have and what they'd take, separated by commas",
                i + 1
            ));
        }
        let list: Vec<String> = f[2..]
            .iter()
            .flat_map(|s| s.split([';', '|']))
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect();
        rows.push((f[0].clone(), f[1].clone(), list));
    }
    let same = |a: &str, b: &str| a.to_lowercase() == b.to_lowercase();
    if rows.first().is_some_and(|r| ["who", "name", "person"].iter().any(|h| same(&r.0, h))) {
        rows.remove(0);
    }
    let mut out = Wishes::default();
    let mut ids: HashMap<String, Vec<usize>> = HashMap::new();
    for (who, item, _) in &rows {
        ids.entry(item.to_lowercase()).or_default().push(out.items.len());
        out.items.push((who.clone(), item.clone()));
    }
    for (i, (who, item, list)) in rows.iter().enumerate() {
        for (k, wish) in list.iter().enumerate().filter(|(_, w)| !same(w, item)) {
            match ids.get(&wish.to_lowercase()) {
                Some(all) => {
                    let others = all.iter().filter(|&&j| who.is_empty() || rows[j].0 != *who);
                    out.wishes.extend(others.map(|&j| (i, j, k as u32)));
                }
                None if out.unknown.iter().any(|u| same(u, wish)) => {}
                None => out.unknown.push(wish.clone()),
            }
        }
    }
    out.tidy();
    Ok(out)
}

/// Read wishes in the form math trades use: `(owner) ITEM : WISH WISH WISH`.
pub fn wishes(text: &str) -> Result<Wishes, String> {
    let mut rows: Vec<(String, String, Vec<String>)> = Vec::new();
    let mut official = false;
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_start_matches('\u{feff}').trim();
        if line.starts_with("!BEGIN-OFFICIAL-NAMES") {
            official = true;
        }
        if line.starts_with("!END-OFFICIAL-NAMES") {
            official = false;
            continue;
        }
        if official || line.is_empty() || line.starts_with('#') || line.starts_with('!') {
            continue;
        }
        let (owner, rest) = match line.strip_prefix('(').and_then(|s| s.split_once(')')) {
            Some((owner, rest)) => (owner.trim().to_string(), rest.trim()),
            None => (String::new(), line),
        };
        // The colon is optional: without it, the first word is the item.
        let rest = rest.replace(';', " ");
        let mut words: Vec<&str> = match rest.split_once(':') {
            Some((item, list)) => {
                std::iter::once(item.trim()).chain(list.split_whitespace()).collect()
            }
            None => rest.split_whitespace().collect(),
        };
        if words.is_empty() || words[0].is_empty() || words[0].contains(char::is_whitespace) {
            return Err(format!("line {}: expected (owner) ITEM : WISH WISH", i + 1));
        }
        let item = words.remove(0);
        // Choices belong to one owner, so two owners may use the same name.
        let full = |w: &str| match w.starts_with('%') {
            true => format!("{w} ({})", owner.to_lowercase()),
            false => w.to_string(),
        };
        rows.push((owner.clone(), full(item), words.into_iter().map(full).collect()));
    }
    let mut out = Wishes::default();
    let mut ids = HashMap::new();
    for (owner, item, _) in &rows {
        if ids.insert(item.clone(), out.items.len()).is_some() {
            return Err(format!("{item} is offered twice"));
        }
        out.items.push((owner.clone(), item.clone()));
    }
    for (i, (_, _, list)) in rows.iter().enumerate() {
        for (k, wish) in list.iter().enumerate() {
            match ids.get(wish) {
                Some(&j) if j != i => out.wishes.push((i, j, k as u32)),
                Some(_) => {}
                None if out.unknown.contains(wish) => {}
                None => out.unknown.push(wish.clone()),
            }
        }
    }
    out.tidy();
    Ok(out)
}

/// Write a plan and its prices in the form that `quits-check` reads.
pub fn proof(parties: usize, debts: &[Debt], plan: &Plan) -> String {
    let mut out = format!("quits 1\n{parties} {}\n", debts.len());
    for (d, k) in debts.iter().zip(&plan.cut) {
        let _ = writeln!(out, "{} {} {} {} {k}", d.owes, d.owed, d.amount, d.weight);
    }
    for p in &plan.prices {
        let _ = writeln!(out, "{p}");
    }
    out
}
