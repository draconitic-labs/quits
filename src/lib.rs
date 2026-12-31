//! Cancel debts that run in circles.
//!
//! If A owes B, B owes C and C owes A, part of each debt can be struck out at once and no money
//! moves. [`clear`] finds the plan that strikes out the most, and a price for each party.
//! [`check`] uses those prices to confirm, in one pass over the debts, that no plan strikes out
//! more. The check is proved in Lean 4, in the `lean` folder of the repository.
//!
//! ```
//! use quits::{check, clear, Debt};
//!
//! let debts = [Debt::new(0, 1, 50), Debt::new(1, 2, 30), Debt::new(2, 0, 40)];
//! let plan = clear(3, &debts);
//! assert_eq!(plan.cut, [30, 30, 30]);
//! assert!(check(3, &debts, &plan.cut, &plan.prices).is_ok());
//! ```
#![forbid(unsafe_code)]

mod next;
mod solve;
pub mod text;

pub use next::{Missing, next};
pub use solve::clear;

/// `owes` owes `owed` an `amount`. Striking out one unit of it is worth `weight`.
///
/// Most debts have the weight 1. A higher weight strikes that debt out first, 0 uses it only to
/// close a circle, and a negative weight uses it only when that frees enough other debt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Debt {
    pub owes: usize,
    pub owed: usize,
    pub amount: u64,
    pub weight: i32,
}

impl Debt {
    pub fn new(owes: usize, owed: usize, amount: u64) -> Self {
        Debt { owes, owed, amount, weight: 1 }
    }
}

/// How much of each debt to strike out, and a price for each party.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub cut: Vec<u64>,
    pub prices: Vec<i64>,
}

/// The first thing wrong with a plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The plan and the debts have different lengths.
    Length,
    /// This debt names a party that doesn't exist.
    Party(usize),
    /// The plan strikes out more of this debt than there is.
    TooMuch(usize),
    /// This party would stop owing one amount and stop being owed another.
    Uneven(usize),
    /// The prices don't agree with the plan at this debt, so they don't show that it is the best.
    Price(usize),
}

impl std::fmt::Display for Fault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Fault::Length => write!(f, "the plan and the debts have different lengths"),
            Fault::Party(i) => write!(f, "debt {i} names a party that doesn't exist"),
            Fault::TooMuch(i) => write!(f, "debt {i} would be struck out by more than its amount"),
            Fault::Uneven(v) => write!(f, "party {v} would end up with a different balance"),
            Fault::Price(i) => write!(f, "the prices don't agree with the plan at debt {i}"),
        }
    }
}

impl std::error::Error for Fault {}

/// Confirm that a plan leaves everyone's balance alone and that no plan is worth more.
///
/// One pass over the debts and one over the parties.
pub fn check(parties: usize, debts: &[Debt], cut: &[u64], prices: &[i64]) -> Result<(), Fault> {
    if cut.len() != debts.len() || prices.len() != parties {
        return Err(Fault::Length);
    }
    let mut balance = vec![0i128; parties];
    for (i, (d, &k)) in debts.iter().zip(cut).enumerate() {
        if d.owes >= parties || d.owed >= parties {
            return Err(Fault::Party(i));
        }
        if k > d.amount {
            return Err(Fault::TooMuch(i));
        }
        let gap = prices[d.owes] as i128 - prices[d.owed] as i128;
        if (k < d.amount && (d.weight as i128) > gap) || (k > 0 && gap > d.weight as i128) {
            return Err(Fault::Price(i));
        }
        balance[d.owes] += k as i128;
        balance[d.owed] -= k as i128;
    }
    match balance.iter().position(|&b| b != 0) {
        Some(v) => Err(Fault::Uneven(v)),
        None => Ok(()),
    }
}

/// One circle: the debts in it, in order, and the amount struck out of each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circle {
    pub debts: Vec<usize>,
    pub amount: u64,
}

/// Split a plan into circles, the ones that strike out the most in all first. A plan with `m` debts gives at most `m`.
pub fn circles(parties: usize, debts: &[Debt], cut: &[u64]) -> Vec<Circle> {
    let mut left = cut.to_vec();
    let mut from: Vec<Vec<usize>> = vec![Vec::new(); parties];
    for (i, d) in debts.iter().enumerate() {
        if left[i] > 0 {
            from[d.owes].push(i);
        }
    }
    for list in &mut from {
        list.sort_by_key(|&i| left[i]);
    }
    let mut found = Vec::new();
    let mut at = vec![usize::MAX; parties];
    for start in 0..parties {
        let (mut path, mut v): (Vec<usize>, usize) = (Vec::new(), start);
        loop {
            while from[v].last().is_some_and(|&i| left[i] == 0) {
                from[v].pop();
            }
            let Some(&i) = from[v].last() else { break };
            at[v] = path.len();
            path.push(i);
            v = debts[i].owed;
            if at[v] == usize::MAX {
                continue;
            }
            let ring = path.split_off(at[v]);
            let amount = ring.iter().map(|&i| left[i]).min().unwrap_or(0);
            for &i in &ring {
                left[i] -= amount;
                at[debts[i].owes] = usize::MAX;
            }
            found.push(Circle { debts: ring, amount });
            if path.is_empty() {
                v = start;
            }
        }
        debug_assert!(path.is_empty());
    }
    found.sort_by_key(|c| std::cmp::Reverse(c.amount as u128 * c.debts.len() as u128));
    found
}
