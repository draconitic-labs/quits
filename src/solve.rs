use crate::{Debt, Plan};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

struct Edge {
    to: usize,
    room: u64,
    cost: i64,
}

/// Edges come in pairs: `e` and its reverse `e ^ 1`.
struct Graph {
    edges: Vec<Edge>,
    from: Vec<Vec<usize>>,
}

impl Graph {
    fn add(&mut self, u: usize, v: usize, room: u64, cost: i64) {
        self.from[u].push(self.edges.len());
        self.edges.push(Edge { to: v, room, cost });
        self.from[v].push(self.edges.len());
        self.edges.push(Edge { to: u, room: 0, cost: -cost });
    }
}

/// Find the plan that is worth the most, and the prices that show it.
///
/// It starts by striking out every debt that is worth something, which leaves some parties having
/// given up too much. It then makes everyone even again at the lowest cost, by putting debts back.
///
/// # Panics
/// If a debt names a party that is not below `parties`, or if one party owes or is owed more than
/// `u64::MAX` in all.
pub fn clear(parties: usize, debts: &[Debt]) -> Plan {
    let (source, sink) = (parties, parties + 1);
    let mut g = Graph { edges: Vec::new(), from: vec![Vec::new(); parties + 2] };
    let mut uneven = vec![0i128; parties];
    for d in debts {
        if d.weight < 0 {
            g.add(d.owed, d.owes, d.amount, -(d.weight as i64));
        } else {
            g.add(d.owes, d.owed, d.amount, d.weight as i64);
            uneven[d.owes] += d.amount as i128;
            uneven[d.owed] -= d.amount as i128;
        }
    }
    for (v, &b) in uneven.iter().enumerate() {
        let room = u64::try_from(b.unsigned_abs()).expect("a party's total fits in 64 bits");
        if b > 0 {
            g.add(source, v, room, 0);
        } else if b < 0 {
            g.add(v, sink, room, 0);
        }
    }

    let n = parties + 2;
    let mut price = vec![0i64; n];
    loop {
        // Shortest distances from the source, with the prices taken off so no edge is negative.
        let mut dist = vec![i64::MAX; n];
        dist[source] = 0;
        let mut heap = BinaryHeap::from([Reverse((0i64, source))]);
        while let Some(Reverse((far, u))) = heap.pop() {
            if far > dist[u] {
                continue;
            }
            for &e in &g.from[u] {
                let Edge { to, room, cost } = g.edges[e];
                let next = far + cost + price[u] - price[to];
                if room > 0 && next < dist[to] {
                    dist[to] = next;
                    heap.push(Reverse((next, to)));
                }
            }
        }
        if dist[sink] == i64::MAX {
            break;
        }
        let end = dist[sink];
        for v in 0..n {
            price[v] += dist[v].min(end);
        }
        // Send all there is room for along the shortest paths.
        while let Some(level) = levels(&g, &price, source, sink) {
            let mut next = vec![0; n];
            push(&mut g, &price, &level, &mut next, source, sink);
        }
    }

    // What is struck out is the room on the edge that runs from the debtor to the creditor.
    let cut = debts.iter().enumerate();
    let cut = cut.map(|(i, d)| g.edges[2 * i + usize::from(d.weight < 0)].room).collect();
    // Distances grow along a debt and prices fall, so turn them over. The lowest price is 0.
    let high = price[..parties].iter().copied().max().unwrap_or(0);
    let prices = price[..parties].iter().map(|&p| high - p).collect();
    Plan { cut, prices }
}

fn open(g: &Graph, price: &[i64], u: usize, e: usize) -> bool {
    let edge = &g.edges[e];
    edge.room > 0 && edge.cost + price[u] == price[edge.to]
}

fn levels(g: &Graph, price: &[i64], source: usize, sink: usize) -> Option<Vec<u32>> {
    let mut level = vec![u32::MAX; g.from.len()];
    level[source] = 0;
    let mut queue = VecDeque::from([source]);
    while let Some(u) = queue.pop_front() {
        for &e in &g.from[u] {
            let v = g.edges[e].to;
            if level[v] == u32::MAX && open(g, price, u, e) {
                level[v] = level[u] + 1;
                queue.push_back(v);
            }
        }
    }
    (level[sink] != u32::MAX).then_some(level)
}

/// Fill the level graph, keeping the path in a list so long paths can't overflow the stack.
fn push(g: &mut Graph, price: &[i64], level: &[u32], next: &mut [usize], source: usize, sink: usize) {
    let mut path: Vec<usize> = Vec::new();
    let mut u = source;
    loop {
        if u == sink {
            let room = path.iter().map(|&e| g.edges[e].room).min().unwrap_or(0);
            for &e in &path {
                g.edges[e].room -= room;
                g.edges[e ^ 1].room += room;
            }
            let full = path.iter().position(|&e| g.edges[e].room == 0).unwrap_or(0);
            u = g.edges[path[full] ^ 1].to;
            path.truncate(full);
            continue;
        }
        match g.from[u].get(next[u]) {
            Some(&e) => {
                let v = g.edges[e].to;
                if open(g, price, u, e) && level[v] == level[u].wrapping_add(1) {
                    path.push(e);
                    u = v;
                } else {
                    next[u] += 1;
                }
            }
            None => match path.pop() {
                Some(e) => {
                    u = g.edges[e ^ 1].to;
                    next[u] += 1;
                }
                None => return,
            },
        }
    }
}
