import BondCheck.Sound

namespace BondCheck

/-- Exact thresholds used to start the large-order estimates in §§3.3–3.5 and 4.3. -/
def Thresholds : Prop :=
  (128:ℚ)/378 < 34/100 ∧ (128:ℚ)/500 < 34/100 ∧
  129*((11:ℚ)/12)^128 < 1 ∧
  ((143:ℚ)/144)^128/(1-129*(11/12)^128)^2 < 412/1000 ∧
  (412:ℚ)/1000 < (66/100)^2 ∧
  (128:ℚ)/378 * (1+(2*12+1)*(4/(12-1)^2)) < 1 ∧
  (128:ℚ)/1500 * (1+2/12+4/(12-2)^3 +
      (2*12+1)*(4/12+7/(12-1)^2+8/(12-2)^3)) < 952/1000 ∧
  (952:ℚ)/1000 < 1 ∧
  4*7*((128:ℚ)/(128-7)) < 2^(7-1:ℕ) ∧
  4*8*((128:ℚ)/(128-8)) < 2^(8-1:ℕ) ∧
  4*9*11 < (2:ℕ)^9 ∧
  (12:ℚ)/11*(6+11/11+6/121) < 8 ∧
  1+(26:ℚ)/12*8+25/12*(21/2) < 45 ∧
  ((3:ℚ)/2)^4+25/6*(10*(3/2)^4+11) < 270 ∧
  ((129:ℚ)/128*(1+7/129))^4 < 2 ∧
  ((129:ℚ)/128*(1+7/129))^3 < 2 ∧
  ((129:ℚ)/128*(3/2))^4 < 9 ∧
  ((129:ℚ)/128*(3/2))^3 < 9 ∧
  ((27:ℚ)/4)^3 < 18^2 ∧
  129^2*(((27:ℚ)/32)^129+129*(18/64)^129) < 1 ∧
  ((130:ℚ)/129)^2*(27/32) < 1 ∧
  ((130:ℚ)/129)^3*(18/64) < 1

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem thresholds : Thresholds := by norm_num [Thresholds]

def tail (h w : ℕ) : Prop := 128^2*(w^2*(h+1)^64+128*w^3) < (h+1)^128

/-- Equation (16) at order 128, after clearing the denominators. -/
theorem tail128 (h : ℕ) (hl : 1 ≤ h) (hu : h ≤ 63) :
    tail h ((128+h).choose h) := by
  have p : (List.range 63).all (fun j =>
    let i := j+1
    let w := binom (128+i) i
    decide (128^2*(w^2*(i+1)^64+128*w^3) < (i+1)^128)) = true := by decide +kernel
  have a := List.all_eq_true.mp p (h-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hl, binom_eq, decide_eq_true_eq] at a
  exact a

end BondCheck
