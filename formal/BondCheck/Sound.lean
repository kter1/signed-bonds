import BondCheck.Rows
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BondCheck

theorem windows_at {α : Type} {xs : List α} {p : α → α → α → Bool}
    (h : windows xs p = true) (k : ℕ) (hk : k + 2 < xs.length) :
    p xs[k] xs[k+1] xs[k+2] = true := by
  have hh : k < (xs.zip (xs.tail.zip xs.tail.tail)).length := by
    simp only [List.length_zip, List.length_tail]
    omega
  have w := List.all_eq_true.mp h _ (List.getElem_mem hh)
  simp only [List.getElem_zip, List.getElem_tail] at w
  exact w

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · simp only [fact_eq, Nat.choose_eq_factorial_div_factorial (by assumption : k ≤ n)]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def entry (xs : Row) (k : ℕ) : ℕ := xs[k]?.getD 0

theorem entry_at {xs : Row} {k : ℕ} (hk : k < xs.length) :
    entry xs k = xs[k] := by simp [entry, List.getElem?_eq_getElem hk]

abbrev SeqQ := ℕ → ℚ
def E (n k : ℕ) : ℚ := entry (euler n) k
def R (b c k : ℕ) : ℚ := (entry (T b c) k : ℚ) / (c+1).factorial
def V (n b c k : ℕ) : ℕ :=
  (b+1)*fact (c+1)*entry (euler n) k - 2*n*entry (T b c) k

/-- A strict positivity and two-sided neighbor certificate. -/
structure Fits (n : ℕ) (e x : SeqQ) : Prop where
  pos : ∀ k, k < n → 0 < x k
  left : ∀ k, k+2 < n → x k * x k * e (k+2) < x (k+1) * x (k+1) * e k
  right : ∀ k, k+2 < n → x (k+2) * x (k+2) * e k < x (k+1) * x (k+1) * e (k+2)

structure StrictLC (n : ℕ) (x : SeqQ) : Prop where
  pos : ∀ k, k < n → 0 < x k
  strict : ∀ k, k+2 < n → x k * x (k+2) < x (k+1) * x (k+1)

theorem base_sound {n : ℕ} (h : baseTest n = true) : StrictLC n (E n) := by
  simp only [baseTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hpos⟩, hw⟩ := h
  constructor
  · intro k hk
    have hk' : k < (euler n).length := by omega
    have := of_decide_eq_true (List.all_eq_true.mp hpos _ (List.getElem_mem hk'))
    rw [E, entry_at hk']
    exact_mod_cast this
  · intro k hk
    have hw' := of_decide_eq_true (windows_at hw k (by omega))
    simp only [E, entry_at (show k < (euler n).length by omega),
      entry_at (show k+1 < (euler n).length by omega),
      entry_at (show k+2 < (euler n).length by omega)]
    exact_mod_cast hw'

theorem paired_at {n b c k : ℕ} (h : k < (paired n b c).length) :
    (paired n b c)[k] = (entry (euler n) k, V n b c k) := by
  have h' := h
  simp only [paired, List.length_zipWith] at h'
  simp only [paired, List.getElem_zipWith, V, entry_at (show k < (euler n).length by omega),
    entry_at (show k < (T b c).length by omega)]

theorem from_row {b c n : ℕ} (hn : n=b+c+1) (h : rowTest b c = true) :
    Fits n (E n) (fun k => (V n b c k : ℚ)) := by
  simp only [rowTest, ← hn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he, ht⟩, hp⟩, hw⟩, _⟩ := h
  have len : (paired n b c).length = n := by simp [paired, he, ht]
  have adj (k : ℕ) (hk : k+2<n) := windows_at hw k (by omega)
  constructor
  · intro k hk
    have h' := List.all_eq_true.mp hp _ (List.getElem_mem (show k < (paired n b c).length by omega))
    simp only [paired_at, decide_eq_true_eq] at h'
    exact_mod_cast h'
  · intro k hk
    have t := adj k hk
    simp only [paired_at, neighbors, Bool.and_eq_true, decide_eq_true_eq] at t
    unfold E
    exact_mod_cast t.1
  · intro k hk
    have t := adj k hk
    simp only [paired_at, neighbors, Bool.and_eq_true, decide_eq_true_eq] at t
    unfold E
    exact_mod_cast t.2

theorem scaled_correction {n b c k : ℕ} (h : 0 < V n b c k) :
    (V n b c k : ℚ) / (c+1).factorial =
      ((b:ℚ)+1)*E n k - 2*n*R b c k := by
  have hf : (0:ℚ) < (c+1).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold V at *
  rw [Nat.cast_sub (show 2*n*entry (T b c) k ≤ (b+1)*fact (c+1)*entry (euler n) k by omega), fact_eq]
  unfold E R
  push_cast
  field_simp
end BondCheck
