import BondCheck.Small

/-! A separate check of the combinatorial weights used in the nine small cases.
The tuples here are ordered. The flag means that a zero entry is required. -/
namespace BondCheck.Weights

def tuples (cap : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | r+1 => (List.range (cap+1)).flatMap fun i => (tuples cap r).map (i :: ·)

def matchesSum (z : Nat) (need : Bool) (xs : List Nat) : Bool :=
  decide (xs.sum = z) && (!need || xs.any (· == 0))

def table (cap r z : Nat) (need : Bool) : Nat :=
  if r = 0 then (if z=0 ∧ need=false then 1 else 0)
  else if need then withZero r cap z else ways cap r z

def next (cap r z : Nat) (need : Bool) : Nat :=
  ((List.range (cap+1)).map fun i =>
    if i ≤ z then table cap r (z-i) (need && i != 0) else 0).sum

def cell (cap r z : Nat) : Bool :=
  decide (table cap (r+1) z true = next cap r z true) &&
  decide (table cap (r+1) z false = next cap r z false)

def cells (cap : Nat) := (List.range 5).all fun r => (List.range 41).all (cell cap r)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

private theorem cap0 : cells 0 = true := by decide +kernel
private theorem cap1 : cells 1 = true := by decide +kernel
private theorem cap2 : cells 2 = true := by decide +kernel
private theorem cap3 : cells 3 = true := by decide +kernel
private theorem cap4 : cells 4 = true := by decide +kernel
private theorem cap5 : cells 5 = true := by decide +kernel
private theorem cap6 : cells 6 = true := by decide +kernel
private theorem cap7 : cells 7 = true := by decide +kernel
private theorem cap8 : cells 8 = true := by decide +kernel

theorem recurrence {cap r z : Nat} (hc : cap ≤ 8) (hr : r < 5) (hz : z ≤ 40) (need : Bool) :
    table cap (r+1) z need = next cap r z need := by
  have h : cells cap = true := by
    have : cap=0 ∨ cap=1 ∨ cap=2 ∨ cap=3 ∨ cap=4 ∨ cap=5 ∨ cap=6 ∨ cap=7 ∨ cap=8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cap0
    · exact cap1
    · exact cap2
    · exact cap3
    · exact cap4
    · exact cap5
    · exact cap6
    · exact cap7
    · exact cap8
  have e := List.all_eq_true.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr))
    z (List.mem_range.mpr (by omega))
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at e
  cases need
  · exact e.2
  · exact e.1

theorem table_correct (cap r z : Nat) (need : Bool)
    (hc : cap ≤ 8) (hr : r ≤ 5) (hz : z ≤ 40) :
    table cap r z need = (tuples cap r).countP (matchesSum z need) := by
  induction r generalizing z need with
  | zero =>
    cases need <;> by_cases h : z=0 <;> simp [table,tuples,matchesSum,h,eq_comm]
  | succ r ih =>
    rw [recurrence hc (by omega) hz, next, tuples, List.countP_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.countP_map]
    split
    · rename_i hi
      rw [ih _ _ (by omega) (by omega)]
      apply List.countP_congr
      intro x _
      simp only [Function.comp_apply, matchesSum, List.sum_cons, List.any_cons,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      by_cases he : i=0 <;> cases need <;>
        simp [he, show x.sum = z-i ↔ i+x.sum=z by omega]
    · rename_i hi
      symm
      apply List.countP_eq_zero.mpr
      intro x _
      have hne : i+x.sum ≠ z := by omega
      simp [matchesSum,hne]

theorem withZero_correct (a cap z : Nat) (ha : 1 ≤ a)
    (hu : a ≤ 5) (hc : cap ≤ 8) (hz : z ≤ 40) :
    withZero a cap z = (tuples cap a).countP (matchesSum z true) := by
  simpa [table, show a ≠ 0 by omega] using table_correct cap a z true hc hu hz


def below (v : Nat) (need : Bool) (xs : List Nat) : Bool :=
  decide (xs.sum < v) && (!need || xs.any (· == 0))

theorem partition_sum (xs : List (List Nat)) (v : Nat) (need : Bool) :
    xs.countP (below v need) =
        ((List.range v).map (fun z => xs.countP (matchesSum z need))).sum := by
  induction v with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    apply List.countP_eq_zero.mpr
    intro x _
    simp [below]
  | succ v ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ← ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    clear ih
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.countP_cons, ih]
      by_cases h : (!need || x.any (· == 0)) = true
      · simp only [below,matchesSum,h,Bool.and_true,decide_eq_true_eq]
        split <;> split <;> split <;> omega
      · simp [below,matchesSum,show (!need || x.any (· == 0)) = false by
            cases e : (!need || x.any (· == 0)) <;> simp_all]

def subtotal (cap r v : Nat) (need : Bool) :=
  ((List.range v).map fun z => table cap r z need).sum

theorem subtotal_eq (cap r v : Nat) (need : Bool) (hm : cap ≤ 8) (hr : r ≤ 5)
    (hv : v ≤ 8) : subtotal cap r v need = (tuples cap r).countP (below v need) := by
  rw [partition_sum, subtotal]
  congr 1
  apply List.map_congr_left
  intro z hz
  exact table_correct cap r z need hm hr (by have := List.mem_range.mp hz; omega)

theorem subtract_zero (xs : List (List Nat)) (v : Nat) :
    xs.countP (below v false) =
      xs.countP (below v true) +
      xs.countP (fun x => decide (x.sum < v) && !(x.any (· == 0))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, ih]
    cases h : x.any (· == 0) <;> simp [below,h] <;> omega

def bins (cap : Nat) : Bool :=
  (List.range 5).all fun j => (List.range cap).all fun k =>
    let r := j+1
    let v := k+1
    let t := subtotal cap r v false
    decide (binom (v+r-1) r = t) &&
    decide (binom (v-1) r + subtotal cap r v true = t)

theorem allBins : (List.range 9).all bins = true := by decide +kernel

theorem outside_counts (cap r v : Nat) (hm : cap ≤ 8) (hl : 1 ≤ r) (hr : r ≤ 5)
    (hp : 1 ≤ v) (hv : v ≤ cap) :
    binom (v+r-1) r = (tuples cap r).countP (fun x => decide (x.sum < v)) ∧
    binom (v-1) r = (tuples cap r).countP
      (fun x => decide (x.sum < v) && !(x.any (· == 0))) := by
  have h := List.all_eq_true.mp allBins cap (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp (List.all_eq_true.mp h (r-1) (List.mem_range.mpr (by omega)))
     (v-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hl,Nat.sub_add_cancel hp,Bool.and_eq_true,
    decide_eq_true_eq,subtotal_eq _ _ _ _ hm hr (show v ≤ 8 by omega)] at z
  refine ⟨?_, ?_⟩
  · rw [z.1]
    apply List.countP_congr
    intro x _
    simp [below]
  have q := subtract_zero (tuples cap r) v
  omega

end BondCheck.Weights
#print axioms BondCheck.Weights.withZero_correct
#print axioms BondCheck.Weights.outside_counts
