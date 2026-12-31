/-!
# Cancelling debts in circles

If A owes B, B owes C and C owes A, part of each debt can be struck out at once and no money moves.
A plan says how much of every debt to strike out. This file proves what a plan does to the people in
it, and that a list of prices, one for each party, is enough to show that no plan strikes out more.
-/

namespace Quits

/-- `owes` owes `owed` an `amount`. Striking out one unit of it is worth `weight`. -/
structure Debt where
  owes : Nat
  owed : Nat
  amount : Nat
  weight : Int := 1
deriving Repr, DecidableEq

/-- A debt next to the part of it that a plan strikes out. -/
abbrev Row := Debt × Nat

/-- What `v` stops owing. -/
def drops (rows : List Row) (v : Nat) : Int :=
  (rows.map fun r => if r.1.owes = v then (r.2 : Int) else 0).sum

/-- What `v` stops being owed. -/
def loses (rows : List Row) (v : Nat) : Int :=
  (rows.map fun r => if r.1.owed = v then (r.2 : Int) else 0).sum

/-- What a plan is worth: with every weight 1, the total struck out. -/
def worth (rows : List Row) : Int :=
  (rows.map fun r => r.1.weight * (r.2 : Int)).sum

/-- A plan is fair when it strikes out no more of a debt than there is, and everyone stops owing
exactly as much as they stop being owed. -/
structure Fair (ds : List Debt) (plan : List Nat) : Prop where
  length : plan.length = ds.length
  within : ∀ r ∈ ds.zip plan, r.2 ≤ r.1.amount
  even : ∀ v, drops (ds.zip plan) v = loses (ds.zip plan) v

/-- What is left of one debt. -/
def left (r : Row) : Debt := ⟨r.1.owes, r.1.owed, r.1.amount - r.2, r.1.weight⟩

/-- The debts that are left. -/
def after (ds : List Debt) (plan : List Nat) : List Debt := (ds.zip plan).map left

/-- All that `v` owes. -/
def owing (ds : List Debt) (v : Nat) : Int :=
  (ds.map fun d => if d.owes = v then (d.amount : Int) else 0).sum

/-- All that `v` is owed. -/
def due (ds : List Debt) (v : Nat) : Int :=
  (ds.map fun d => if d.owed = v then (d.amount : Int) else 0).sum

/-! ### Nobody ends up worse off -/

private theorem owing_rows (rows : List Row) (h : ∀ r ∈ rows, r.2 ≤ r.1.amount) (v : Nat) :
    owing (rows.map left) v
      = owing (rows.map (·.1)) v - drops rows v := by
  induction rows with
  | nil => simp [owing, drops]
  | cons r rows ih =>
    have h1 := h r (by simp)
    have h2 := ih fun r hr => h r (by simp [hr])
    simp only [owing, drops, left, List.map_cons, List.sum_cons] at h2 ⊢
    split <;> omega

private theorem due_rows (rows : List Row) (h : ∀ r ∈ rows, r.2 ≤ r.1.amount) (v : Nat) :
    due (rows.map left) v
      = due (rows.map (·.1)) v - loses rows v := by
  induction rows with
  | nil => simp [due, loses]
  | cons r rows ih =>
    have h1 := h r (by simp)
    have h2 := ih fun r hr => h r (by simp [hr])
    simp only [due, loses, left, List.map_cons, List.sum_cons] at h2 ⊢
    split <;> omega

private theorem zip_fst (ds : List Debt) (plan : List Nat) (h : plan.length = ds.length) :
    (ds.zip plan).map (·.1) = ds := by
  apply List.map_fst_zip; omega

/-- What someone is owed, less what they owe, is the same before and after. -/
theorem position_same {ds plan} (f : Fair ds plan) (v : Nat) :
    due (after ds plan) v - owing (after ds plan) v = due ds v - owing ds v := by
  have h1 := owing_rows (ds.zip plan) f.within v
  have h2 := due_rows (ds.zip plan) f.within v
  rw [zip_fst ds plan f.length] at h1 h2
  have h3 := f.even v
  unfold after
  omega

/-- No debt grows, and no debt appears between two people who had none: debt number `i` is still
between the same two people and is no larger. -/
theorem no_debt_grows {ds plan} (_ : Fair ds plan) (i : Nat) (h : i < (after ds plan).length) :
    ∃ h' : i < ds.length,
      (after ds plan)[i].owes = ds[i].owes ∧ (after ds plan)[i].owed = ds[i].owed ∧
      (after ds plan)[i].amount ≤ ds[i].amount := by
  have hl : i < ds.length := by
    simp only [after, List.length_map, List.length_zip] at h; omega
  exact ⟨hl, by simp [after, left]⟩

/-! ### Prices show that a plan is the best one -/

/-- Sum over the parties `0, …, n-1`. -/
def total (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => total n f + f n

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

private theorem total_add (n : Nat) (f g : Nat → Int) :
    total n (fun v => f v + g v) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem total_congr (n : Nat) (f g : Nat → Int) (h : ∀ v, f v = g v) :
    total n f = total n g := by
  rw [funext h]

private theorem total_one (n s : Nat) (c : Int) (p : Nat → Int) (h : s < n) :
    total n (fun v => p v * (if s = v then c else 0)) = p s * c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [total]
    by_cases hs : s = n
    · subst hs
      have : total s (fun v => p v * (if s = v then c else 0)) = 0 := by
        have aux : ∀ m, m ≤ s → total m (fun v => p v * (if s = v then c else 0)) = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [total]
            rw [ihm (by omega), ite_eq_right (by omega)]; simp
        exact aux s (Nat.le_refl s)
      simp [this]
    · rw [ih (by omega), ite_eq_right hs]; simp

/-- Adding up a price difference along every debt is the same as adding up, party by party, the
price times how uneven the plan is there. -/
private theorem price_sum (n : Nat) (p : Nat → Int) (rows : List Row)
    (h : ∀ r ∈ rows, r.1.owes < n ∧ r.1.owed < n) :
    (rows.map fun r => (p r.1.owes - p r.1.owed) * (r.2 : Int)).sum
      = total n fun v => p v * (drops rows v - loses rows v) := by
  induction rows with
  | nil => simp [drops, loses, total_zero]
  | cons r rows ih =>
    have hr := h r (by simp)
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun r hr => h r (by simp [hr])]
    have e1 := total_one n r.1.owes (r.2 : Int) p hr.1
    have e2 := total_one n r.1.owed (-(r.2 : Int)) p hr.2
    rw [Int.sub_mul, Int.sub_eq_add_neg, ← Int.mul_neg, ← e1, ← e2, ← total_add, ← total_add]
    apply total_congr
    intro v
    simp only [drops, loses, List.map_cons, List.sum_cons]
    rw [← Int.mul_add, ← Int.mul_add]
    congr 1
    split <;> split <;> omega

private theorem even_price {n : Nat} {p : Nat → Int} {rows : List Row} (h : ∀ r ∈ rows, r.1.owes < n ∧ r.1.owed < n)
    (e : ∀ v, drops rows v = loses rows v) :
    (rows.map fun r => (p r.1.owes - p r.1.owed) * (r.2 : Int)).sum = 0 := by
  rw [price_sum n p rows h, total_congr n _ (fun _ => 0), total_zero]
  intro v; rw [e v]; simp

/-- The prices agree with a plan: a debt that isn't fully struck out has a price difference of at
least its weight, and one that is touched has a price difference of at most its weight. -/
def Agree (p : Nat → Int) (rows : List Row) : Prop :=
  ∀ r ∈ rows, (r.2 < r.1.amount → r.1.weight ≤ p r.1.owes - p r.1.owed) ∧
    (0 < r.2 → p r.1.owes - p r.1.owed ≤ r.1.weight)

/-- The same condition as three equations, for a proof system that only multiplies and adds: `a` and
`b` are how far the weight is above and below the price difference. -/
theorem agree_of_split {p : Nat → Int} {rows : List Row} (a b : Row → Nat)
    (h : ∀ r ∈ rows, r.2 ≤ r.1.amount ∧
      r.1.weight - (p r.1.owes - p r.1.owed) = (a r : Int) - (b r : Int) ∧
      a r * (r.1.amount - r.2) = 0 ∧ b r * r.2 = 0) : Agree p rows := by
  intro r hr
  obtain ⟨h1, h2, h3, h4⟩ := h r hr
  have h3 := Nat.mul_eq_zero.mp h3
  have h4 := Nat.mul_eq_zero.mp h4
  constructor <;> intro <;> omega

private theorem gap (p : Nat → Int) : ∀ (ds : List Debt) (x y : List Nat),
    x.length = ds.length → y.length = ds.length →
    Agree p (ds.zip x) → (∀ r ∈ ds.zip y, r.2 ≤ r.1.amount) →
    worth (ds.zip y) - ((ds.zip y).map fun r => (p r.1.owes - p r.1.owed) * (r.2 : Int)).sum
      ≤ worth (ds.zip x) - ((ds.zip x).map fun r => (p r.1.owes - p r.1.owed) * (r.2 : Int)).sum
  | [], x, y, _, _, _, _ => by simp [worth]
  | d :: ds, [], _, h, _, _, _ => by simp at h
  | d :: ds, _ :: _, [], _, h, _, _ => by simp at h
  | d :: ds, a :: x, b :: y, hx, hy, ha, hb => by
    have ih := gap p ds x y (by simpa using hx) (by simpa using hy)
      (fun r hr => ha r (by simp [hr])) (fun r hr => hb r (by simp [hr]))
    have h1 := ha (d, a) (by simp)
    have h2 := hb (d, b) (by simp)
    simp only [worth, List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    simp only at h1 h2
    have key : (d.weight - (p d.owes - p d.owed)) * (b : Int)
        ≤ (d.weight - (p d.owes - p d.owed)) * (a : Int) := by
      rcases Int.lt_trichotomy (d.weight - (p d.owes - p d.owed)) 0 with hlt | heq | hgt
      · have : a = 0 := by
          rcases Nat.eq_zero_or_pos a with h | h
          · exact h
          · have := h1.2 h; omega
        subst this
        have := Int.mul_nonneg (a := -(d.weight - (p d.owes - p d.owed))) (b := (b : Int))
          (by omega) (by omega)
        rw [Int.neg_mul] at this
        simp only [Int.natCast_zero, Int.mul_zero]; omega
      · rw [heq]; simp
      · have hab : b ≤ a := by
          rcases Nat.lt_or_ge a d.amount with h | h
          · have := h1.1 h; omega
          · omega
        exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.sub_mul d.weight, Int.sub_mul d.weight] at key
    omega

/-- If prices agree with a fair plan, no fair plan is worth more. -/
theorem best {n ds plan} {p : Nat → Int} (f : Fair ds plan)
    (inside : ∀ d ∈ ds, d.owes < n ∧ d.owed < n) (a : Agree p (ds.zip plan))
    (other : List Nat) (g : Fair ds other) :
    worth (ds.zip other) ≤ worth (ds.zip plan) := by
  have key := gap p ds plan other f.length g.length a g.within
  have m : ∀ (z : List Nat), ∀ r ∈ ds.zip z, r.1.owes < n ∧ r.1.owed < n := by
    intro z r hr
    exact inside r.1 (List.of_mem_zip hr).1
  rw [even_price (m other) g.even, even_price (m plan) f.even] at key
  omega

/-! ### No circle is left -/

private theorem drops_add : ∀ (ds : List Debt) (x y : List Nat), x.length = ds.length →
    y.length = ds.length → ∀ v,
    drops (ds.zip (List.zipWith (· + ·) x y)) v = drops (ds.zip x) v + drops (ds.zip y) v
  | [], x, y, _, _, v => by simp [drops]
  | d :: ds, [], _, h, _, _ => by simp at h
  | d :: ds, _ :: _, [], _, h, _ => by simp at h
  | d :: ds, a :: x, b :: y, hx, hy, v => by
    have ih := drops_add ds x y (by simpa using hx) (by simpa using hy) v
    simp only [drops, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split <;> omega

private theorem loses_add : ∀ (ds : List Debt) (x y : List Nat), x.length = ds.length →
    y.length = ds.length → ∀ v,
    loses (ds.zip (List.zipWith (· + ·) x y)) v = loses (ds.zip x) v + loses (ds.zip y) v
  | [], x, y, _, _, v => by simp [loses]
  | d :: ds, [], _, h, _, _ => by simp at h
  | d :: ds, _ :: _, [], _, h, _ => by simp at h
  | d :: ds, a :: x, b :: y, hx, hy, v => by
    have ih := loses_add ds x y (by simpa using hx) (by simpa using hy) v
    simp only [loses, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split <;> omega

private theorem worth_add : ∀ (ds : List Debt) (x y : List Nat), x.length = ds.length →
    y.length = ds.length →
    worth (ds.zip (List.zipWith (· + ·) x y)) = worth (ds.zip x) + worth (ds.zip y)
  | [], x, y, _, _ => by simp [worth]
  | d :: ds, [], _, h, _ => by simp at h
  | d :: ds, _ :: _, [], _, h => by simp at h
  | d :: ds, a :: x, b :: y, hx, hy => by
    have ih := worth_add ds x y (by simpa using hx) (by simpa using hy)
    simp only [worth, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.natCast_add, Int.mul_add]; omega

private theorem after_zip : ∀ (ds : List Debt) (x y : List Nat), x.length = ds.length →
    y.length = ds.length →
    (∀ v, drops ((after ds x).zip y) v = drops (ds.zip y) v) ∧
    (∀ v, loses ((after ds x).zip y) v = loses (ds.zip y) v) ∧
    ((∀ r ∈ ds.zip x, r.2 ≤ r.1.amount) → (∀ r ∈ (after ds x).zip y, r.2 ≤ r.1.amount) →
      ∀ r ∈ ds.zip (List.zipWith (· + ·) x y), r.2 ≤ r.1.amount)
  | [], x, y, _, _ => by simp [after, drops, loses]
  | d :: ds, [], _, h, _ => by simp at h
  | d :: ds, _ :: _, [], _, h => by simp at h
  | d :: ds, a :: x, b :: y, hx, hy => by
    obtain ⟨i1, i2, i3⟩ := after_zip ds x y (by simpa using hx) (by simpa using hy)
    refine ⟨fun v => ?_, fun v => ?_, fun h1 h2 r hr => ?_⟩
    · have := i1 v
      simp only [drops, after, left, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      omega
    · have := i2 v
      simp only [loses, after, left, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      omega
    · simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.mem_cons] at hr
      rcases hr with rfl | hr
      · have := h1 (d, a) (by simp)
        have := h2 (left (d, a), b) (by simp [after])
        simp only [left] at *; omega
      · exact i3 (fun r hr => h1 r (by simp [hr]))
          (fun r hr => h2 r (by simp only [after] at hr ⊢; simp [hr])) r hr

private theorem worth_pos : ∀ (ds : List Debt) (y : List Nat), y.length = ds.length →
    (∀ d ∈ ds, 0 < d.weight) → worth (ds.zip y) ≤ 0 → ∀ k ∈ y, k = 0
  | [], y, h, _, _ => by
    have : y = [] := by simpa using h
    simp [this]
  | d :: ds, [], h, _, _ => by simp at h
  | d :: ds, b :: y, hy, hw, hle => by
    have pos : ∀ (ds : List Debt) (y : List Nat), (∀ d ∈ ds, 0 < d.weight) →
        0 ≤ worth (ds.zip y) := by
      intro ds
      induction ds with
      | nil => intro y _; simp [worth]
      | cons d ds ih =>
        intro y hw
        cases y with
        | nil => simp [worth]
        | cons b y =>
          have h1 := ih y fun d hd => hw d (by simp [hd])
          have h2 := Int.mul_nonneg (a := d.weight) (b := (b : Int))
            (Int.le_of_lt (hw d (by simp))) (by omega)
          simp only [worth, List.zip_cons_cons, List.map_cons, List.sum_cons] at h1 ⊢
          omega
    have h1 := pos ds y fun d hd => hw d (by simp [hd])
    have hd := hw d (by simp)
    have h2 := Int.mul_nonneg (a := d.weight) (b := (b : Int)) (Int.le_of_lt hd) (by omega)
    have h3 : worth ((d :: ds).zip (b :: y)) = d.weight * (b : Int) + worth (ds.zip y) := by
      simp [worth]
    have hb : b = 0 := by
      rcases Nat.eq_zero_or_pos b with h | h
      · exact h
      · have := Int.mul_pos hd (by omega : (0 : Int) < (b : Int)); omega
    have rest := worth_pos ds y (by simpa using hy) (fun d hd => hw d (by simp [hd])) (by omega)
    intro k hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact hb
    · exact rest k hk

/-- After the best plan, no circle is left: the only fair plan for what remains strikes out nothing. -/
theorem no_circle_left {n ds plan} {p : Nat → Int} (f : Fair ds plan)
    (inside : ∀ d ∈ ds, d.owes < n ∧ d.owed < n) (a : Agree p (ds.zip plan))
    (counts : ∀ d ∈ ds, 0 < d.weight)
    (more : List Nat) (g : Fair (after ds plan) more) : ∀ k ∈ more, k = 0 := by
  have hl : more.length = ds.length := by
    have := g.length; have := f.length
    simp only [after, List.length_map, List.length_zip] at *; omega
  obtain ⟨h1, h2, h3⟩ := after_zip ds plan more f.length hl
  have both : Fair ds (List.zipWith (· + ·) plan more) := by
    refine ⟨by simp [f.length, hl], h3 f.within g.within, fun v => ?_⟩
    rw [drops_add ds plan more f.length hl, loses_add ds plan more f.length hl]
    have := f.even v
    have := g.even v
    rw [h1, h2] at this
    omega
  have := best f inside a _ both
  rw [worth_add ds plan more f.length hl] at this
  exact worth_pos ds more hl counts (by omega)

/-! ### The program that checks a plan -/

/-- Add `k` to entry `i`. -/
def bump (t : Array Int) (i : Nat) (k : Int) : Array Int := t.modify i (· + k)

/-- Go through the debts once and keep, for each party, what it stops owing less what it stops
being owed. -/
def tally (t : Array Int) (rows : List Row) : Array Int :=
  rows.foldl (fun t r => bump (bump t r.1.owes r.2) r.1.owed (-(r.2 : Int))) t

/-- Check a plan and its prices in one pass over the debts and one over the parties. -/
def check (n : Nat) (ds : List Debt) (plan : List Nat) (p : Array Int) : Bool :=
  plan.length == ds.length &&
  (ds.zip plan).all (fun r =>
    let gap := p.getD r.1.owes 0 - p.getD r.1.owed 0
    decide (r.1.owes < n) && decide (r.1.owed < n) && decide (r.2 ≤ r.1.amount) &&
    (decide (r.2 = r.1.amount) || decide (r.1.weight ≤ gap)) &&
    (decide (r.2 = 0) || decide (gap ≤ r.1.weight))) &&
  (tally (Array.replicate n 0) (ds.zip plan)).all (· == 0)

private theorem bump_size (t : Array Int) (i : Nat) (k : Int) : (bump t i k).size = t.size := by
  simp [bump]

private theorem bump_get (t : Array Int) (i : Nat) (k : Int) (v : Nat) (h : v < t.size) :
    (bump t i k)[v]'(by simpa [bump] using h) = t[v] + if i = v then k else 0 := by
  simp only [bump, Array.getElem_modify]
  split <;> simp

private theorem tally_get (rows : List Row) : ∀ (t : Array Int) (v : Nat) (h : v < t.size),
    ∃ h' : v < (tally t rows).size, (tally t rows)[v] = t[v] + (drops rows v - loses rows v) := by
  induction rows with
  | nil => intro t v h; exact ⟨h, by simp [tally, drops, loses]⟩
  | cons r rows ih =>
    intro t v h
    obtain ⟨h', e⟩ := ih (bump (bump t r.1.owes r.2) r.1.owed (-(r.2 : Int))) v
      (by simpa [bump_size] using h)
    refine ⟨h', ?_⟩
    change (tally (bump (bump t r.1.owes r.2) r.1.owed (-(r.2 : Int))) rows)[v] = _
    rw [e, bump_get _ _ _ _ (by simpa [bump_size] using h), bump_get _ _ _ _ h]
    simp only [drops, loses, List.map_cons, List.sum_cons]
    split <;> split <;> omega

private theorem outside (n v : Nat) (hv : ¬ v < n) (rows : List Row)
    (h : ∀ r ∈ rows, r.1.owes < n ∧ r.1.owed < n) : drops rows v = 0 ∧ loses rows v = 0 := by
  induction rows with
  | nil => simp [drops, loses]
  | cons r rows ih =>
    have := h r (by simp)
    obtain ⟨h1, h2⟩ := ih fun r hr => h r (by simp [hr])
    simp only [drops, loses, List.map_cons, List.sum_cons] at h1 h2 ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

/-- When the check says yes, the plan is fair and no fair plan is worth more. -/
theorem check_sound {n ds plan p} (h : check n ds plan p = true) :
    Fair ds plan ∧ ∀ other, Fair ds other → worth (ds.zip other) ≤ worth (ds.zip plan) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hl, hr⟩, ht⟩ := h
  have ins : ∀ r ∈ ds.zip plan, r.1.owes < n ∧ r.1.owed < n := fun r m => (hr r m).1.1.1
  have f : Fair ds plan := by
    refine ⟨hl, fun r m => (hr r m).1.1.2, fun v => ?_⟩
    by_cases hv : v < n
    · obtain ⟨h', e⟩ := tally_get (ds.zip plan) (Array.replicate n 0) v (by simpa using hv)
      have z := Array.all_eq_true.mp ht v h'
      simp only [beq_iff_eq] at z
      rw [z] at e
      simp only [Array.getElem_replicate] at e
      omega
    · have := outside n v hv _ ins; omega
  refine ⟨f, fun other g => ?_⟩
  refine best (n := n) (p := fun v => p.getD v 0) f ?_ ?_ other g
  · intro d hd
    rw [← zip_fst ds plan hl] at hd
    obtain ⟨r, m, rfl⟩ := List.mem_map.mp hd
    exact ins r m
  · intro r m
    have := hr r m
    refine ⟨fun lt => ?_, fun pos => ?_⟩
    · rcases this.1.2 with h | h <;> omega
    · rcases this.2 with h | h <;> omega

/-! ### Swaps are the same thing

Each item has an owner, and a wish `(i, j)` says that the owner of `i` would take `j` for it. Give
every item two parties, `2i` and `2i + 1`, with a debt of 1 between them, and let every wish be a
debt of 1 from `2i + 1` to `2j`. A fair plan for those debts is a round of swaps. -/

/-- The debts that stand for a set of wishes. Swapping item `i` is worth `value i`. -/
def swaps (items : Nat) (wishes : List (Nat × Nat)) (value : Nat → Int) : List Debt :=
  (List.range items).map (fun i => ⟨2 * i, 2 * i + 1, 1, value i⟩) ++
    wishes.map fun w => ⟨2 * w.1 + 1, 2 * w.2, 1, 0⟩

/-- How many items the owner of `i` gets for it. -/
def gets (wishes : List (Nat × Nat)) (granted : List Nat) (i : Nat) : Int :=
  ((wishes.zip granted).map fun r => if r.1.1 = i then (r.2 : Int) else 0).sum

/-- How many people item `i` goes to. -/
def goes (wishes : List (Nat × Nat)) (granted : List Nat) (i : Nat) : Int :=
  ((wishes.zip granted).map fun r => if r.1.2 = i then (r.2 : Int) else 0).sum

private theorem wish_rows (value : Nat → Int) (i : Nat) : ∀ (ws : List (Nat × Nat)) (g : List Nat),
    let rows := (ws.map fun w => (⟨2 * w.1 + 1, 2 * w.2, 1, 0⟩ : Debt)).zip g
    drops rows (2 * i) = 0 ∧ loses rows (2 * i) = goes ws g i ∧
    drops rows (2 * i + 1) = gets ws g i ∧ loses rows (2 * i + 1) = 0
  | [], g => by simp [drops, loses, goes, gets]
  | w :: ws, [] => by simp [drops, loses, goes, gets]
  | w :: ws, k :: g => by
    obtain ⟨h1, h2, h3, h4⟩ := wish_rows value i ws g
    simp only [drops, loses, goes, gets, List.map_cons, List.zip_cons_cons, List.sum_cons]
      at h1 h2 h3 h4 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ite_eq_right (by omega)]; omega
    · rw [h2]; congr 1; split <;> split <;> omega
    · rw [h3]; congr 1; split <;> split <;> omega
    · rw [ite_eq_right (by omega)]; omega

private theorem item_rows (value : Nat → Int) (i : Nat) : ∀ (is : List Nat) (m : List Nat),
    let rows := (is.map fun j => (⟨2 * j, 2 * j + 1, 1, value j⟩ : Debt)).zip m
    loses rows (2 * i) = 0 ∧ drops rows (2 * i + 1) = 0 ∧
    drops rows (2 * i) = loses rows (2 * i + 1)
  | [], m => by simp [drops, loses]
  | j :: is, [] => by simp [drops, loses]
  | j :: is, k :: m => by
    obtain ⟨h1, h2, h3⟩ := item_rows value i is m
    simp only [drops, loses, List.map_cons, List.zip_cons_cons, List.sum_cons] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega)]; omega
    · rw [h3]; congr 1; split <;> split <;> omega

private theorem item_once (value : Nat → Int) (i : Nat) : ∀ (is : List Nat) (m : List Nat),
    is.Nodup →
    (∀ r ∈ (is.map fun j => (⟨2 * j, 2 * j + 1, 1, value j⟩ : Debt)).zip m, r.2 ≤ r.1.amount) →
    0 ≤ drops ((is.map fun j => (⟨2 * j, 2 * j + 1, 1, value j⟩ : Debt)).zip m) (2 * i) ∧
    drops ((is.map fun j => (⟨2 * j, 2 * j + 1, 1, value j⟩ : Debt)).zip m) (2 * i) ≤ 1 ∧
    (i ∉ is →
      drops ((is.map fun j => (⟨2 * j, 2 * j + 1, 1, value j⟩ : Debt)).zip m) (2 * i) = 0)
  | [], m, _, _ => by simp [drops]
  | j :: is, [], _, _ => by simp [drops]
  | j :: is, k :: m, nd, h => by
    have nd' := List.nodup_cons.mp nd
    obtain ⟨h1, h2, h3⟩ := item_once value i is m nd'.2 fun r hr => h r (by simp [hr])
    have hk := h (⟨2 * j, 2 * j + 1, 1, value j⟩, k) (by simp)
    simp only [drops, List.map_cons, List.zip_cons_cons, List.sum_cons] at h1 h2 h3 hk ⊢
    by_cases e : j = i
    · subst e
      have := h3 nd'.1
      rw [ite_eq_left rfl]
      refine ⟨by omega, by omega, fun hn => absurd (List.mem_cons_self) hn⟩
    · rw [ite_eq_right (by omega)]
      refine ⟨by omega, by omega, fun hn => ?_⟩
      have := h3 fun hm => hn (List.mem_cons_of_mem _ hm)
      omega

private theorem drops_append (a b : List Row) (v : Nat) :
    drops (a ++ b) v = drops a v + drops b v := by simp [drops]

private theorem loses_append (a b : List Row) (v : Nat) :
    loses (a ++ b) v = loses a v + loses b v := by simp [loses]

/-- In a round of swaps, nobody gives an item away without getting one they wished for in its place,
and no item goes to two people. -/
theorem swap_fair {items wishes value} {moved granted : List Nat} (hm : moved.length = items)
    (f : Fair (swaps items wishes value) (moved ++ granted)) (i : Nat) :
    gets wishes granted i = goes wishes granted i ∧ goes wishes granted i ≤ 1 := by
  have cut : (swaps items wishes value).zip (moved ++ granted) =
      ((List.range items).map fun j => (⟨2 * j, 2 * j + 1, 1, value j⟩ : Debt)).zip moved ++
      (wishes.map fun w => (⟨2 * w.1 + 1, 2 * w.2, 1, 0⟩ : Debt)).zip granted := by
    unfold swaps
    exact List.zip_append (by simp [hm])
  obtain ⟨w1, w2, w3, w4⟩ := wish_rows value i wishes granted
  obtain ⟨i1, i2, i3⟩ := item_rows value i (List.range items) moved
  obtain ⟨_, o2, _⟩ := item_once value i (List.range items) moved List.nodup_range
    fun r hr => f.within r (by rw [cut]; exact List.mem_append_left _ hr)
  have e1 := f.even (2 * i)
  have e2 := f.even (2 * i + 1)
  rw [cut, drops_append, loses_append] at e1 e2
  omega

end Quits
