use crate::{Debt, Plan};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

/// A debt that isn't there. Its first unit would raise the total struck out by `gain`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Missing {
    pub owes: usize,
    pub owed: usize,
    pub gain: i64,
}

/// Which new debts of weight 1 would strike out the most, the best first and at most `most`.
///
/// `plan` must be one that [`crate::check`] accepts. A new debt from A to B is worth 1 itself, and
/// it can go round with whatever else still leads from B back to A, so this looks for the best way
/// from every B to every A. The prices keep every step of that search from being negative.
pub fn next(parties: usize, debts: &[Debt], plan: &Plan, most: usize) -> Vec<Missing> {
    let price = |v: usize| plan.prices[v];
    // A debt that's left can be struck out, and one that was struck out can be put back.
    let mut from: Vec<Vec<(usize, i64)>> = vec![Vec::new(); parties];
    for (d, &k) in debts.iter().zip(&plan.cut) {
        let slack = price(d.owes) - price(d.owed) - d.weight as i64;
        if k < d.amount {
            from[d.owes].push((d.owed, slack));
        }
        if k > 0 {
            from[d.owed].push((d.owes, -slack));
        }
    }
    let mut found = Vec::new();
    for owed in 0..parties {
        let mut dist = vec![i64::MAX; parties];
        dist[owed] = 0;
        let mut heap = BinaryHeap::from([Reverse((0, owed))]);
        while let Some(Reverse((far, u))) = heap.pop() {
            if far > dist[u] {
                continue;
            }
            for &(v, slack) in &from[u] {
                if far + slack < dist[v] {
                    dist[v] = far + slack;
                    heap.push(Reverse((dist[v], v)));
                }
            }
        }
        for (owes, &far) in dist.iter().enumerate() {
            if owes != owed && far < i64::MAX {
                let gain = 1 + price(owed) - price(owes) - far;
                if gain > 0 {
                    found.push(Missing { owes, owed, gain });
                }
            }
        }
        // Keep the list short while going through many parties.
        if found.len() > 4 * most + parties {
            found.sort_by_key(|m| Reverse(m.gain));
            found.truncate(most);
        }
    }
    found.sort_by_key(|m| Reverse(m.gain));
    found.truncate(most);
    found
}
