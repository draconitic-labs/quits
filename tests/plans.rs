use quits::{Debt, Fault, check, circles, clear, next, text};

/// A small generator of repeatable numbers.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

fn worth(debts: &[Debt], cut: &[u64]) -> i128 {
    debts.iter().zip(cut).map(|(d, &k)| d.weight as i128 * k as i128).sum()
}

/// Try every plan.
fn best_of_all(parties: usize, debts: &[Debt]) -> i128 {
    let mut cut = vec![0; debts.len()];
    let mut best = 0;
    loop {
        let mut balance = vec![0i64; parties];
        for (d, &k) in debts.iter().zip(&cut) {
            balance[d.owes] += k as i64;
            balance[d.owed] -= k as i64;
        }
        if balance.iter().all(|&b| b == 0) {
            best = best.max(worth(debts, &cut));
        }
        let Some(i) = (0..debts.len()).find(|&i| cut[i] < debts[i].amount) else {
            return best;
        };
        cut[..i].fill(0);
        cut[i] += 1;
    }
}

#[test]
fn small_ledgers_match_trying_everything() {
    let mut r = Rng(20261231);
    for _ in 0..3000 {
        let n = 2 + r.below(4) as usize;
        let debts: Vec<Debt> = (0..1 + r.below(7))
            .map(|_| Debt {
                owes: r.below(n as u64) as usize,
                owed: r.below(n as u64) as usize,
                amount: r.below(4),
                weight: r.below(6) as i32 - 2,
            })
            .collect();
        let plan = clear(n, &debts);
        assert_eq!(check(n, &debts, &plan.cut, &plan.prices), Ok(()), "{debts:?} {plan:?}");
        assert_eq!(worth(&debts, &plan.cut), best_of_all(n, &debts), "{debts:?}");
    }
}

#[test]
fn circles_add_up_to_the_plan() {
    let mut r = Rng(7);
    for _ in 0..300 {
        let n = 3 + r.below(40) as usize;
        let debts: Vec<Debt> = (0..r.below(200))
            .map(|_| Debt::new(r.below(n as u64) as usize, r.below(n as u64) as usize, r.below(1000)))
            .collect();
        let plan = clear(n, &debts);
        check(n, &debts, &plan.cut, &plan.prices).unwrap();
        let mut sum = vec![0; debts.len()];
        for ring in circles(n, &debts, &plan.cut) {
            assert!(ring.amount > 0);
            for (k, &i) in ring.debts.iter().enumerate() {
                let next = ring.debts[(k + 1) % ring.debts.len()];
                assert_eq!(debts[i].owed, debts[next].owes);
                sum[i] += ring.amount;
            }
        }
        assert_eq!(sum, plan.cut);
    }
}

#[test]
fn bad_plans_are_refused() {
    let debts = [Debt::new(0, 1, 50), Debt::new(1, 2, 30), Debt::new(2, 0, 40)];
    let plan = clear(3, &debts);
    assert_eq!(plan.cut, [30, 30, 30]);
    let p = &plan.prices;
    assert_eq!(check(3, &debts, &[31, 31, 31], p), Err(Fault::TooMuch(1)));
    assert_eq!(check(3, &debts, &[30, 30], p), Err(Fault::Length));
    assert!(check(3, &debts, &[29, 29, 29], p).is_err());
    assert!(check(3, &debts, &[31, 30, 30], p).is_err());
    assert!(check(3, &debts, &[0, 0, 0], &[0, 0, 0]).is_err());
    assert_eq!(check(2, &debts, &[30, 30, 30], &p[..2]), Err(Fault::Party(1)));
}

#[test]
fn debts_are_read_as_written() {
    let led = text::debts("From,To,Amount\n\"Smith, J\",Lee,\"$1,200.50\"\nLee\t\"Smith, J\"\t7\n");
    let led = led.unwrap();
    assert_eq!(led.names, ["Smith, J", "Lee"]);
    assert_eq!(led.debts, [Debt::new(0, 1, 12005), Debt::new(1, 0, 70)]);
    assert_eq!(led.show(12005), "1,200.5");
    assert!(text::debts("a,b,1\na,b,many\n").is_err());
    assert!(text::debts("a,b,-1\nc,d,-3\n").is_err());
    assert_eq!(text::debts("").unwrap().debts, []);
}

#[test]
fn a_choice_spends_one_item_only() {
    // Ann would give either book for the map, and wants only one map.
    let w = text::wishes(
        "(ann) BOOK1 : %map\n(ann) BOOK2 : %map\n(ann) %map : MAP1 MAP2\n\
         (bo) MAP1 : BOOK1 BOOK2\n(cy) MAP2 : BOOK1 BOOK2\n",
    )
    .unwrap();
    let debts = w.debts();
    let (plan, rings) = w.plan(&debts);
    check(2 * w.items.len(), &debts, &plan.cut, &plan.prices).unwrap();
    assert_eq!(rings.concat().len(), 2);
}

/// Several people can have the same thing, and the first choices win when that costs no swap.
#[test]
fn tables_of_swaps() {
    let w = text::swaps(
        "who,has,would take\nAna,Mon,Tue; Wed\nBen,tue,mon\nCy,Wed,Mon\nDee,Mon,Wed\nEli,Fri,Sun; Mon",
    )
    .unwrap();
    assert_eq!(w.unknown, ["Sun"]);
    let debts = w.debts();
    let (plan, rings) = w.plan(&debts);
    assert!(check(2 * w.items.len(), &debts, &plan.cut, &plan.prices).is_ok());
    let mut moved: Vec<usize> = rings.concat();
    moved.sort_unstable();
    assert_eq!(moved, [0, 1, 2, 3]);
    // Ana takes Tuesday, the first thing on her list, so Dee gets Wednesday.
    let gets = |i: usize| w.wishes.iter().zip(&plan.cut[5..]).find(|(x, c)| x.0 == i && **c > 0).unwrap().0.1;
    assert_eq!((gets(0), gets(3)), (1, 2));
}

/// For every pair, what `next` says is what a new debt of 1 really adds.
#[test]
fn new_debts_free_what_they_say() {
    let mut r = Rng(77);
    for _ in 0..500 {
        let n = 2 + r.below(5) as usize;
        let debts: Vec<Debt> = (0..1 + r.below(12))
            .map(|_| Debt {
                weight: r.below(5) as i32 - 1,
                ..Debt::new(r.below(n as u64) as usize, r.below(n as u64) as usize, r.below(4))
            })
            .collect();
        let plan = clear(n, &debts);
        let before = worth(&debts, &plan.cut);
        let list = next(n, &debts, &plan, n * n);
        assert!(list.is_sorted_by_key(|m| std::cmp::Reverse(m.gain)));
        for a in 0..n {
            for b in (0..n).filter(|&b| b != a) {
                let mut with = debts.clone();
                with.push(Debt::new(a, b, 1));
                let added = worth(&with, &clear(n, &with).cut) - before;
                let said = list.iter().find(|m| (m.owes, m.owed) == (a, b)).map_or(0, |m| m.gain);
                assert_eq!(added, said as i128, "{a} -> {b} in {debts:?}");
            }
        }
    }
}
