import BondCheck.Mixing
import BondCheck.Correction
import BondCheck.AllRows
import BondCheck.Extras

namespace BondCheck

/-- The coefficient of t^k in A_n - 2 Σ R_{b,n-1-b}. Repetitions count separately.
All terms refer to the defining series, independently of the executable tests. -/
def corrected (n : ℕ) (bs : List ℕ) (k : ℕ) : ℚ :=
  eulerSeries n k - 2 * (bs.map fun b => correctionSeries b (n-1-b) k).sum

theorem corrected_eq {n : ℕ} (hn : 1 ≤ n) (bs : List ℕ) (ha : Admissible n bs) :
    corrected n bs = H n bs := by
  funext k
  unfold corrected H corrections
  have he : eulerSeries n k = E n k := congrFun (euler_ident n hn).symm k
  rw [he]
  have h : (bs.map (fun b => correctionSeries b (n-1-b) k)) =
      bs.map (fun b => R b (n-1-b) k) := by
    apply List.map_congr_left
    intro b h
    rw [correction_ident b (n-1-b) (ha b h).1]
  rw [h]

theorem support_H {n k : ℕ} (hk : n ≤ k) (bs : List ℕ) (ha : Admissible n bs) :
    H n bs k = 0 := by
  have zero : corrections n bs k = 0 := by
    induction bs with
    | nil => simp [corrections]
    | cons b bs ih =>
      have h := (ha b (by simp)).2
      have r : R b (n-1-b) k = 0 := by
        simp only [R, T_support b (n-1-b) k (by omega), Nat.cast_zero, zero_div]
      have rest := ih (fun a ha' => ha a (by simp [ha']))
      simp [corrections] at rest ⊢
      rw [r, rest, zero_add]
  simp [H, E, euler_support n k hk, zero]

/-- Proposition 4 in the finite range, for every admissible list, including the
empty list. Coefficients are defined by (2), with the Eulerian generating identity. -/
theorem proposition4 (n : ℕ) (bs : List ℕ)
    (hn : 4 ≤ n) (hu : n ≤ 127)
    (hstars : ∀ b ∈ bs, 1 ≤ b ∧ b + 3 ≤ n)
    (hsize : (bs.map (fun b => b+1)).sum ≤ n) :
    (∀ k, k < n → 0 < corrected n bs k) ∧
    (∀ k, k+2 < n → corrected n bs k * corrected n bs (k+2) <
                       corrected n bs (k+1) * corrected n bs (k+1)) ∧
    (∀ k, n ≤ k → corrected n bs k = 0) := by
  rw [corrected_eq (by omega) bs hstars]
  have he := base_sound (extras n hn (by omega)).1
  have ht : ∀ b, 1 ≤ b → b+3 ≤ n → rowTest b (n-1-b) = true :=
    fun b hb hb' => row_valid b (n-1-b) hb (by omega) (by omega)
  have h := mixture_strict he (by omega) ht bs hstars hsize
  exact ⟨h.pos, h.strict, fun _ hk => support_H hk bs hstars⟩
end BondCheck
