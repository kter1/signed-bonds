import BondCheck.Small
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace BondCheck

/-- The two remaining tests after the upper bound on the scaled shift. -/
def tests (a d t L U V s : ℕ) : Prop :=
  a*t ≤ a*L + a*V + (d-1)*s ∧
  (a = 1 ∨ a*a*t ≤ a*U + a*(a-1)*V + (a*d-d-a)*s)

private theorem ceil_le (x y p v : ℕ) (hp : 0<p) :
    ceilDiv (x-y) p ≤ v ↔ x ≤ y+p*v := by
  rw [ceilDiv, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul, Nat.mul_comm v p]
  omega

theorem threshold_iff {a d t A m L U V : ℕ} (ha : 1 ≤ a) :
    threshold a d t A m L U ≤ V ↔ tests a d t L U V (min (a*(m-A)) (min (a*L) (U-t))) := by
  unfold threshold tests
  dsimp only
  rw [max_le_iff,ceil_le _ _ _ _ ha]
  by_cases h : a=1
  · rw [if_pos h]; simp only [h, eq_self, true_or, Nat.zero_le, and_true]
    omega
  · rw [if_neg h,ceil_le _ _ _ _ (Nat.mul_pos ha (by omega))]
    simp only [h, false_or]
    constructor <;> rintro ⟨x,y⟩ <;> constructor <;> omega

private theorem monotone_tests {a d t L U V s z : ℕ}
    (hz : s ≤ z) (h : tests a d t L U V s) : tests a d t L U V z := by
  obtain ⟨h₁,h₂⟩ := h
  have f := Nat.mul_le_mul_left (d-1) hz
  have g := Nat.mul_le_mul_left (a*d-d-a) hz
  exact ⟨by omega, by omega⟩

-- If the outside maximum cuts the shift short, its contribution to V
-- already makes the two tests automatic at that endpoint.
private theorem capped {a d t L U V q : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d)
    (hu : t+q ≤ U) (hv : a*t ≤ a*V+q) : tests a d t L U V q := by
  constructor
  · have : q ≤ (d-1)*q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ d-1 by omega)
    omega
  · by_cases h : a=1
    · exact Or.inl h
    right
    have hp : 2 ≤ a := by omega
    have e : a*d-d-a+a = (a-1)*d := by
      have he : a*d = (a-1)*d+d := by
        conv => lhs; lhs; rw [← Nat.sub_add_cancel ha]
        ring
      have he' := Nat.mul_le_mul_left (a-1) hd
      omega
    calc
      a*a*t = a*t + (a-1)*(a*t) := by
        rw [Nat.add_comm (a*t), ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha, Nat.mul_assoc]
      _ ≤ a*t + (a-1)*(a*V+q) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _
      _ ≤ a*t + (a-1)*(a*V) + ((a-1)*d)*q := by
        have hh : (a-1)*q ≤ (a-1)*d*q := by
          apply Nat.mul_le_mul_right
          simpa using Nat.mul_le_mul_left (a-1) (show 1 ≤ d by omega)
        rw [Nat.mul_add]
        omega
      _ = a*(t+q)+a*(a-1)*V+(a*d-d-a)*q := by rw [← e]; ring
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left a hu) _) _

/-- Comparison with the original scaled endpoint test in §5.2, including
the cap from the maximum outside potential w. -/
theorem shift_criterion {a d t A m L U V w : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d)
    (ht : t ≤ m) (hu : t ≤ U) (hw : w ≤ V) :
    threshold a d t A m L U ≤ V ↔
      tests a d t L U V (min (a*(m-w)) (min (a*(m-A)) (min (a*L) (U-t)))) := by
  rw [threshold_iff ha]
  set s := min (a*(m-A)) (min (a*L) (U-t))
  constructor
  · intro h
    by_cases hq : s ≤ a*(m-w)
    · rwa [min_eq_right hq]
    · rw [min_eq_left (le_of_not_ge hq)]
      apply capped ha hd
      · unfold s at hq
        omega
      · rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left a (by omega)
  · exact monotone_tests (min_le_right _ _)

/-- Real feasibility at a scaled endpoint. Here s = a times a real shift,
and cap is the integral upper bound on that scaled shift. -/
theorem real_endpoint (a d t L U V cap : ℕ) :
    tests a d t L U V cap ↔
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ cap ∧
        (↑(a*t) : ℝ) ≤ ↑(a*L+a*V) + ↑(d-1:ℕ)*s ∧
        (a=1 ∨ (↑(a*a*t) : ℝ) ≤ ↑(a*U+a*(a-1)*V) + ↑(a*d-d-a:ℕ)*s) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨cap, Nat.cast_nonneg _, le_rfl, ?_, ?_⟩
    · exact_mod_cast h₁
    · rcases h₂ with rfl|h
      · exact Or.inl rfl
      · exact Or.inr (by exact_mod_cast h)
  · rintro ⟨s,_,hs,h₁,h₂⟩
    constructor
    · have h := h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs
          (Nat.cast_nonneg (d-1))) _)
      exact_mod_cast h
    · rcases h₂ with rfl|h
      · exact Or.inl rfl
      · have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs
            (Nat.cast_nonneg (a*d-d-a))) _)
        exact Or.inr (by exact_mod_cast h')

theorem unique_fractional (s : ℝ) :
    (0 ≤ s ∧ s ≤ 1 ∧ 1 + 2*s ≥ 2 ∧ 4 - 3*s ≥ 2 ∧ 4 + 3*s ≥ 6) ↔
    s = 2/3 := by
  constructor
  · rintro ⟨_,_,_,a,b⟩; linarith
  · rintro rfl; norm_num
end BondCheck
