# quits

If Ana owes Ben, Ben owes Cy and Cy owes Ana, part of all three debts can be crossed out at once, and nobody pays anything. `quits` reads a list of who owes whom, finds the plan that crosses out the most, and writes a proof that no other plan crosses out more.

[Try it in the browser](https://draconitic.com/quits/): paste a list, watch the circles go, and see why none are left.

![Eleven companies, the government and the debts between them. After the circles are crossed out, every debt that is left goes down a staircase.](examples/pakistan-gas-2026.svg)

These are the debts between Pakistan's gas companies, an oil importer, three refiners and the government at June 30, 2026, from the companies' published accounts. Of Rs 2,196 billion, Rs 78 to 400 billion cancels, [depending on which debts count](https://draconitic.com/quits/pakistan/). The picture counts all 32. Everyone still owes, or is owed, exactly what they did before.

## Use it

You need [Rust](https://rustup.rs) 1.87 or later.

```bash
cargo install --git https://github.com/draconitic-labs/quits
```

Give it a CSV file with one debt on each line: who owes, who is owed, and how much. Any columns after those are ignored.

```console
$ quits pakistan-gas-2026.csv --left left.csv --proof proof.txt
32 debts between 12 parties, 2,196,080.374 in all.
400,240.256 cancels (18.2%) in 14 circles. No plan cancels more.

42,512.459  Sui Southern -> Pakistan Petroleum -> Government -> Sui Southern
24,907.967  Sui Northern -> Sui Southern -> Pakistan Petroleum -> Government -> Sui Northern
...
```

`--left` writes the debts that remain, and `--proof` writes the proof.

A plan is arithmetic, and not an agreement. To carry one out, everyone in the circle has to agree in writing, and the debts have to be real, due and in one currency.

As a library, it has no dependencies:

```rust
use quits::{check, clear, Debt};

let debts = [Debt::new(0, 1, 50), Debt::new(1, 2, 30), Debt::new(2, 0, 40)];
let plan = clear(3, &debts);
assert_eq!(plan.cut, [30, 30, 30]);
assert!(check(3, &debts, &plan.cut, &plan.prices).is_ok());
```

Give a debt a higher `weight` to cross it out first, or a negative one to touch it only when that frees enough of the others.

## Why no plan does better

Along with the plan comes one whole number for each party, which you can think of as the step they stand on. Two rules hold for every debt:

- If any of it is left, it leads down at least one step.
- If any of it was crossed out, it led down one step at most.

A circle ends where it began, so it can't be made only of debts that lead down. No circle is left. The two rules together also show that no other plan crosses out more, however it was found.

Checking the rules takes one pass over the debts. You don't have to trust the program that found the plan, and this one isn't proved. The checker is, in Lean 4, in [`lean/Quits.lean`](lean/Quits.lean):

- **`position_same`:** what each party is owed, less what it owes, is the same before and after.
- **`no_debt_grows`:** no debt gets larger, and no new one appears.
- **`check_sound`:** if the check says yes, the plan is fair and no fair plan is worth more.
- **`no_circle_left`:** when every debt counts, no circle of debts remains.

They use only Lean's standard axioms and don't need Mathlib. To check a proof file, install [Lean 4](https://lean-lang.org/install/) and run:

```bash
cd lean
lake build
.lake/build/bin/quits-check ../proof.txt
```

The checker trusts Lean's compiler, and the short code in [`lean/Main.lean`](lean/Main.lean) that reads the file.

## In zero knowledge

The same two rules let someone prove that a hidden plan is the best one. The circuit never runs the solver, so its size grows in step with the number of debts. For each debt it checks that `weight - (price of owes - price of owed) = a - b`, `a * left = 0` and `b * crossed out = 0`, with `a` and `b` zero or more. [`agree_of_split`](lean/Quits.lean) proves that this is enough.

Proving that a solution is the best one, without running the solver in the circuit, isn't new. [Otti](https://eprint.iacr.org/2021/1436) (2021) does it for linear programs in general. Here, both rules are written directly for debts.

[`zk/`](zk) has a Groth16 circuit on BLS12-377. Who owes whom is public, the amounts, the plan and the prices are secret, and the total crossed out is public.

| Parties | Debts | Constraints, fair plan | Fair and best | To prove | To verify |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 50 | 6,421 | 9,771 | 0.17 s | 6 ms |
| 50 | 200 | 25,651 | 39,051 | 0.70 s | 5 ms |
| 200 | 1,000 | 128,201 | 195,201 | 3.4 s | 12 ms |

That is 128 constraints a debt for a fair plan and 67 more for the best one. The times are single runs on an i5-12400. The circuit is a measurement and hasn't been audited.

## Which debt is missing

`--next` says which new debts would free the most, and how much their first unit would free. In Pakistan's gas trade it's a debt from Oil & Gas Development to the government, such as a dividend: each rupee of it would cancel five. For a club of businesses that cancel their invoices in circles, it says which trade to look for next.

```console
$ quits examples/pakistan-gas-2026.csv --next
...
What the first unit of a new debt would free:
   5  Oil & Gas Development -> Government
   4  Oil & Gas Development -> Sui Northern
...
```

## Swaps

A swap is the same problem. Each person offers one thing, lists what they'd take for it with the best first, and gives it up only if they get one of those. [Try it on the page](https://draconitic.com/quits/swaps/), or in a terminal:

```
$ cat examples/shifts.csv
who,has,would take
Ana,Monday,Tuesday; Friday
Ben,Tuesday,Wednesday
...
$ quits --swaps examples/shifts.csv
7 items and 14 wishes.
7 can change hands, in 2 circles. No plan moves more.

(Ben) Tuesday gets (Cy) Wednesday
(Cy) Wednesday gets (Fay) Friday
...
```

Among the plans that move the most, it picks the one that keeps everyone as close to the top of their list as it can.

It also reads the want lists that board game math trades use, including choices that start with `%`. `swap_fair` proves that everyone who gives something up gets something they listed.

## Speed

On an i5-12400, with made-up debts:

| Debts | Parties | To solve | To check, in Lean |
| ---: | ---: | ---: | ---: |
| 9,873 | 995 | 0.02 s | 0.03 s |
| 198,136 | 19,765 | 1.5 s | 0.4 s |
| 994,156 | 97,910 | 11 s | 2.2 s |

The million debts took 251 MB of memory.

## The examples

- [`pakistan-gas-2026.csv`](examples/pakistan-gas-2026.csv): every line names its report and page. [What it shows, and what would change the figure](https://draconitic.com/quits/pakistan/).
- [`governments-1990.csv`](examples/governments-1990.csv) and [`governments-2025.csv`](examples/governments-2025.csv): what governments of developing countries owed other governments, from the World Bank's [International Debt Statistics](https://datatopics.worldbank.org/debt/ids/) (CC BY 4.0). In 1990 China owed Argentina, Argentina owed Mexico and Mexico owed China. In 2025 there are 1,170 debts and no circle at all.

## License

[Apache-2.0](LICENSE)
