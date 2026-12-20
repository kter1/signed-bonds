import BondCheck.Bounds
import BondCheck.Constants
import BondCheck.Shift

namespace BondCheck

/-- The signed binomial transform of the small count agrees coefficientwise
with the stored lower row. In particular no negative entry was truncated. -/
theorem inner_exact (a d : ℕ) (hd : 2 ≤ d) (ha : d ≤ a+1) (hn : a+d+2 ≤ 9)
    (i : ℕ) (hi : i < a+d+2) :
    (entry (lower a d) i : ℤ) = innerCoeff a d i ∧ 0 < innerCoeff a d i := by
  have b := small_valid a d hd ha hn
  simp only [innerTest, Bool.and_eq_true, decide_eq_true_eq] at b
  obtain ⟨⟨⟨⟨⟨⟨hp,hl⟩,_⟩,_⟩,_⟩,hpos⟩,_⟩ := b
  have w := List.all_eq_true.mp hpos _ (List.getElem_mem
    (show i < ((lower a d).zip (outer (a+d+2) a (d+1))).length by simp [hp,hl,hi]))
  simp only [List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at w
  have hzero : 0 < entry (lower a d) i := by rw [entry_at (by omega)]; exact w.1
  have hid : coefficient (a+d+2) (values a d) i = innerCoeff a d i := by
    unfold coefficient innerCoeff
    congr 1
    apply List.map_congr_left
    intro j hj
    have hji : i-j < (List.range (a+d+2)).length := by simp; omega
    simp only [values, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (show i-j < ((List.range (a+d+2)).map (innerCount a d)).length by simp; omega),
      Option.getD_some, List.getElem_map, List.getElem_range]
  have he : entry (lower a d) i = (innerCoeff a d i).toNat := by
    rw [entry_at (by omega)]
    simp only [lower, List.getElem_map, List.getElem_range,hid]
  rw [he] at hzero ⊢
  omega

def across (start stop : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range (stop+1-start)).map (fun i => f (start+i))).sum

def oneRows (n : ℕ) := n-3
def twoRows (n : ℕ) := (n-1)/2-1

/-- Rows and interior-index totals in the coverage table in Section 5.3,
plus the short identities and the number of small dilations. -/
def Totals : Prop :=
  across 4 127 oneRows = 7750 ∧
  across 4 127 (fun n => oneRows n * (n-2) * 2) = 1302000 ∧
  across 10 127 twoRows = 3835 ∧
  across 10 127 (fun n => twoRows n * (n-2)) = 323497 ∧
  across 5 9 twoRows = 9 ∧ across 5 9 (fun n => twoRows n * (n-2)) = 50 ∧
  across 5 9 (fun n => twoRows n * n) = 68 ∧
  across 4 127 (fun n => if n=4 then 1 else 2) = 247 ∧
  1302000 + 323497 + 50 = (1625547 : ℕ)

set_option maxRecDepth 20000 in
theorem totals : Totals := by unfold Totals; decide +kernel

/-- One statement collecting the domains of the required computations.
The mathematical consequences are proposition4 and interval_strict. -/
theorem finite_verification :
    (∀ b c, 1 ≤ b → 2 ≤ c → b+c+1 ≤ 127 → rowTest b c = true) ∧
    Extras 4 128 ∧
    (∀ a d, 2 ≤ d → d ≤ a+1 → a+d+2 ≤ 9 → innerTest a d = true) ∧
    Thresholds ∧ (∀ h, 1 ≤ h → h ≤ 63 → tail h ((128+h).choose h)) ∧ Totals :=
  ⟨row_valid, extras, small_valid, thresholds, tail128, totals⟩

end BondCheck
