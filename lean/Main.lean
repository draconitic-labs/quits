import Quits

/-!
Reads a proof file, and says whether its plan is fair and the best there is. The answer comes from
`Quits.check`, which `Quits.check_sound` is about.

    quits 1
    PARTIES DEBTS
    OWES OWED AMOUNT WEIGHT STRUCK     one line for each debt
    PRICE                              one line for each party
-/

open Quits

def fail (why : String) : IO UInt32 := do
  IO.eprintln why
  return 2

def readDebt (line : String) : Option (Debt × Nat) := do
  match (line.splitOn " ").filter (· ≠ "") with
  | [a, b, amount, weight, cut] =>
    return (⟨← a.toNat?, ← b.toNat?, ← amount.toNat?, ← weight.toInt?⟩, ← cut.toNat?)
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [path] := args | fail "usage: quits-check FILE"
  let lines := (← IO.FS.lines path).filter (·.trimAscii.toString ≠ "")
  if lines.size < 2 || lines[0]!.trimAscii.toString ≠ "quits 1" then
    return ← fail "this isn't a quits proof file"
  let some [n, m] := ((lines[1]!.splitOn " ").filter (· ≠ "")).mapM String.toNat?
    | fail "line 2 should be the number of parties and the number of debts"
  if lines.size ≠ 2 + m + n then
    return ← fail s!"expected {m} debts and {n} prices, and found {lines.size - 2} lines"
  let mut ds : Array Debt := Array.mkEmpty m
  let mut plan : Array Nat := Array.mkEmpty m
  for i in [2:2 + m] do
    let some (d, k) := readDebt lines[i]! | return ← fail s!"can't read debt {i - 2}"
    ds := ds.push d
    plan := plan.push k
  let mut prices : Array Int := Array.mkEmpty n
  for i in [2 + m:2 + m + n] do
    let some p := lines[i]!.trimAscii.toString.toInt? | return ← fail s!"can't read price {i - 2 - m}"
    prices := prices.push p
  let owed := ds.foldl (fun s d => s + d.amount) 0
  let struck := plan.foldl (· + ·) 0
  if check n ds.toList plan.toList prices then
    IO.println s!"Yes. {struck} of {owed} is struck out, everyone's balance stays the same, and no plan does better."
    return 0
  IO.println "No. The plan isn't fair, or its prices don't show that it is the best."
  return 1
