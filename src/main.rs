use quits::{Debt, Plan, check, circles, clear, next, text};
use std::io::Write;
use std::process::ExitCode;

const HELP: &str = "\
Finds debts that cancel in circles, and proves that no more can be cancelled.

  quits DEBTS.csv             one debt on each line: who owes, who is owed, how much
  quits --swaps SWAPS.csv     one swap on each line: who, what they have, and what they'd take
                              (want lists from math trades work too: (owner) ITEM : WISH WISH)

  --left FILE     write the debts that are left
  --proof FILE    write the proof, for quits-check to read
  --next          say which new debts would free the most
  --all           list every circle, and not only the first 20

Use - to read from standard input.";

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("quits: {why}");
            ExitCode::from(2)
        }
    }
}

fn run(args: Vec<String>) -> Result<(), String> {
    let (mut path, mut left, mut proof) = (None, None, None);
    let (mut swaps, mut all, mut more) = (false, false, false);
    let mut args = args.into_iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{HELP}");
                return Ok(());
            }
            "-V" | "--version" => {
                println!("quits {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            "--swaps" => swaps = true,
            "--all" => all = true,
            "--next" => more = true,
            "--left" => left = Some(args.next().ok_or("--left needs a file name")?),
            "--proof" => proof = Some(args.next().ok_or("--proof needs a file name")?),
            _ if a.starts_with("--") => return Err(format!("there is no option {a}")),
            _ if path.is_none() => path = Some(a),
            _ => return Err("give one file at a time".into()),
        }
    }
    let path = path.ok_or(HELP)?;
    let input = match path.as_str() {
        "-" => std::io::read_to_string(std::io::stdin()),
        p => std::fs::read_to_string(p),
    }
    .map_err(|e| format!("{path}: {e}"))?;
    let most = if all { usize::MAX } else { 20 };

    let (parties, debts, plan, out, rest) = if swaps {
        if left.is_some() {
            return Err("--left is for debts".into());
        }
        if more {
            return Err("--next is for debts".into());
        }
        swap(&input, most)?
    } else {
        settle(&input, most, more)?
    };
    if let Some(p) = left {
        std::fs::write(&p, rest).map_err(|e| format!("{p}: {e}"))?;
    }
    if let Some(p) = proof {
        std::fs::write(&p, text::proof(parties, &debts, &plan)).map_err(|e| format!("{p}: {e}"))?;
    }
    // Whoever reads this may stop early, as `head` does.
    let _ = std::io::stdout().write_all(out.as_bytes());
    Ok(())
}

/// The parties, the debts, the plan, what to print, and the debts that are left.
type Answer = (usize, Vec<Debt>, Plan, String, String);

fn count(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

fn settle(input: &str, most: usize, more: bool) -> Result<Answer, String> {
    let led = text::debts(input)?;
    let n = led.names.len();
    let plan = clear(n, &led.debts);
    check(n, &led.debts, &plan.cut, &plan.prices).map_err(|e| e.to_string())?;
    let owed: u128 = led.debts.iter().map(|d| d.amount as u128).sum();
    let cut: u128 = plan.cut.iter().map(|&k| k as u128).sum();
    let rings = circles(n, &led.debts, &plan.cut);

    let mut out = format!(
        "{} between {}, {} in all.\n",
        count(led.debts.len(), "debt", "debts"),
        count(n, "party", "parties"),
        led.show(owed)
    );
    if rings.is_empty() {
        out += "Nothing cancels: there is no circle.\n";
    } else {
        let share = cut as f64 * 100.0 / owed as f64;
        out += &format!(
            "{} cancels ({share:.1}%) in {}. No plan cancels more.\n\n",
            led.show(cut),
            count(rings.len(), "circle", "circles")
        );
    }
    for ring in rings.iter().take(most) {
        let start = &led.names[led.debts[ring.debts[0]].owes];
        out += &format!("{}  {start}", led.show(ring.amount as u128));
        for &i in &ring.debts {
            out += &format!(" -> {}", led.names[led.debts[i].owed]);
        }
        out.push('\n');
    }
    if rings.len() > most {
        out += &format!("and {} more. Use --all to list them.\n", rings.len() - most);
    }
    if more {
        out += "\nWhat the first unit of a new debt would free:\n";
        for m in next(n, &led.debts, &plan, most) {
            out += &format!("{:>4}  {} -> {}\n", m.gain, led.names[m.owes], led.names[m.owed]);
        }
    }

    let quote = |s: &str| match s.contains([',', '"']) {
        true => format!("\"{}\"", s.replace('"', "\"\"")),
        false => s.to_string(),
    };
    let mut rest = String::from("owes,owed,amount\n");
    for (d, k) in led.debts.iter().zip(&plan.cut) {
        if d.amount > *k {
            let amount = led.show((d.amount - k) as u128).replace(',', "");
            rest += &format!("{},{},{amount}\n", quote(&led.names[d.owes]), quote(&led.names[d.owed]));
        }
    }
    Ok((n, led.debts, plan, out, rest))
}

fn swap(input: &str, most: usize) -> Result<Answer, String> {
    let w = text::swaps(input)?;
    let n = 2 * w.items.len();
    let debts = w.debts();
    let (plan, rings) = w.plan(&debts);
    check(n, &debts, &plan.cut, &plan.prices).map_err(|e| e.to_string())?;
    let real = |i: usize| !w.items[i].1.starts_with('%');
    let items = (0..w.items.len()).filter(|&i| real(i)).count();
    let moved: usize = (0..w.items.len()).filter(|&i| real(i) && plan.cut[i] > 0).count();

    let mut out = format!(
        "{} and {}.\n",
        count(items, "item", "items"),
        count(w.wishes.len(), "wish", "wishes")
    );
    if !w.unknown.is_empty() {
        let (some, more) = w.unknown.split_at(w.unknown.len().min(most));
        out += &format!("Nobody offers {}", some.join(", "));
        out += &if more.is_empty() { ".\n".into() } else { format!(" and {} more.\n", more.len()) };
    }
    if moved == 0 {
        out += "Nothing can be swapped.\n";
    } else {
        out += &format!(
            "{moved} can change hands, in {}. No plan moves more.\n\n",
            count(rings.len(), "circle", "circles")
        );
    }
    let name = |i: usize| match &w.items[i] {
        (owner, item) if owner.is_empty() => item.clone(),
        (owner, item) => format!("({owner}) {item}"),
    };
    for ring in rings.iter().take(most) {
        // The owner of each item gets the next one.
        for (k, &i) in ring.iter().enumerate() {
            out += &format!("{} gets {}\n", name(i), name(ring[(k + 1) % ring.len()]));
        }
        out.push('\n');
    }
    if rings.len() > most {
        out += &format!("and {} more. Use --all to list them.\n", count(rings.len() - most, "circle", "circles"));
    }
    Ok((n, debts, plan, out, String::new()))
}
