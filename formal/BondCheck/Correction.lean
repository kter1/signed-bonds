import BondCheck.Series

namespace BondCheck

theorem diff_first (x : SeqQ) (d : ℕ) :
    diff d (fun k => x k - shift x k) = diff (d+1) x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [diff, ih]
    rfl

theorem diff_scale (x : SeqQ) (a : ℚ) (d : ℕ) :
    diff d (fun k => a * x k) = fun k => a * diff d x k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext k
    rw [diff_succ, ih, diff_succ]
    cases k <;> simp [shift,mul_sub]

theorem F_support (b j : ℕ) : Supported (F b j) (b+1) := by
  induction j with
  | zero => exact fun k hk => euler_support b k (by omega)
  | succ j ih => exact step_support ih j

def seriesInput (b j m : ℕ) : ℚ :=
  (((m:ℚ)+1)^b - (m:ℚ)^b) * (m.ascFactorial j : ℚ)

theorem F_series (b : ℕ) (hb : 1 ≤ b) (j : ℕ) :
    C (F b j) = diff (b+j) (seriesInput b j) := by
  induction j with
  | zero =>
    have h : seriesInput b 0 =
        fun k : ℕ => ((k:ℚ)+1)^b - shift (fun m => ((m:ℚ)+1)^b) k := by
      funext k
      cases k <;> simp [seriesInput,shift,zero_pow (by omega : b ≠ 0)]
    rw [F, euler_ident b hb, h, Nat.add_zero, diff_first]
    rfl
  | succ j ih =>
    have h : seriesInput b (j+1) = indexMul j (seriesInput b j) := by
      funext k
      unfold indexMul seriesInput
      rw [Nat.ascFactorial_succ]
      push_cast
      ring
    funext k
    rw [F, step_q (F_support b j), ih, h, ← Nat.add_assoc, diff_step]
    push_cast
    ring

theorem F_eq (b : ℕ) (hb : 1 ≤ b) (j : ℕ) :
    C (F b j) = fun k => (j.factorial:ℚ) * B b j k := by
  rw [F_series b hb]
  unfold B
  rw [← diff_scale]
  congr 1
  funext m
  unfold seriesInput
  rw [Nat.ascFactorial_eq_factorial_mul_choose']
  push_cast
  ring

theorem T_eq (b c k : ℕ) :
    C (T b c) k = C (F b (c+1)) k + (c+1:ℚ) * shift (C (F b c)) k := by
  have hs : Supported (F b c) (b+c+2) := fun i hi => F_support b c i (by omega)
  rw [T, show F b (c+1) = step c (b+1) 0 0 (F b c) from rfl, step_q hs, step_q (F_support b c)]
  push_cast
  ring

theorem correction_ident (b c : ℕ) (hb : 1 ≤ b) : R b c = correctionSeries b c := by
  funext k
  change C (T b c) k / ((c+1).factorial : ℚ) = _
  rw [T_eq, F_eq b hb, F_eq b hb, Nat.factorial_succ]
  have hpos : (0:ℚ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  have hp : (0:ℚ) < (c:ℚ)+1 := by positivity
  cases k <;> simp only [correctionSeries,shift, Nat.cast_mul, Nat.cast_succ] <;>
    field_simp
  all_goals ring

theorem T_support (b c : ℕ) : Supported (T b c) (b+2) := by
  intro k hk
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
  simp [T,step_tail,F_support b c (i+1) (by omega),F_support b c i (by omega)]

end BondCheck
