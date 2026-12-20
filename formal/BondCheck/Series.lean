import BondCheck.Sound

/-!
Coefficientwise formal series over ℚ. Multiplication by t is `shift`;
multiplication by (1-t)^d is `diff d`. No analytic convergence is required.
-/
namespace BondCheck

def shift (x : SeqQ) : SeqQ
  | 0 => 0
  | k+1 => x k

def diff : ℕ → SeqQ → SeqQ
  | 0, x => x
  | d+1, x => fun k => diff d x k - shift (diff d x) k

def indexMul (j : ℕ) (x : SeqQ) : SeqQ := fun k => (k+j:ℚ)*x k

/-- Coefficients of (1-t)^(b+j) times the series from equation (2).
The factor for j=0 is one, including at m=0. -/
def B (b j : ℕ) : SeqQ :=
  diff (b+j) (fun m => (((m:ℚ)+1)^b - (m:ℚ)^b) * ((m+j-1).choose j : ℚ))

def correctionSeries (b c k : ℕ) : ℚ := B b (c+1) k + shift (B b c) k

def eulerSeries (n : ℕ) := diff (n+1) (fun m => ((m:ℚ)+1)^n)

def C (xs : Row) (k : ℕ) : ℚ := (entry xs k : ℚ)

theorem diff_succ (d : ℕ) (x : SeqQ) (k : ℕ) :
    diff (d+1) x k = diff d x k - shift (diff d x) k := rfl

theorem diff_index (x : SeqQ) (d j k : ℕ) :
    diff d (indexMul j x) k =
      (k+j:ℚ)*diff d x k + d*shift (diff (d-1) x) k := by
  induction d generalizing k with
  | zero => simp [diff,indexMul]
  | succ d ih =>
    cases k with
    | zero =>
      rw [diff_succ, ih, diff_succ]
      simp [shift]
    | succ k =>
      rw [diff_succ, shift, ih, ih, diff_succ d x, shift]
      simp only [Nat.add_sub_cancel, shift, Nat.cast_succ]
      have step₁ : diff d x k = diff (d-1) x k - shift (diff (d-1) x) k ∨ d = 0 := by
        cases d with
        | zero => exact Or.inr rfl
        | succ d => exact Or.inl (by rw [diff]; rfl)
      rcases step₁ with h|h
      · rw [h]; simp only [shift]; ring
      · subst d; ring

theorem diff_step (x : SeqQ) (d j k : ℕ) :
    diff (d+1) (indexMul j x) k =
      (k+j:ℚ)*diff d x k + (d+1-(j:ℚ)-k)*shift (diff d x) k := by
  rw [diff_index, diff_succ d x]
  simp only [Nat.cast_succ, Nat.add_sub_cancel]
  ring

theorem step_head (p q i v : ℕ) (xs : Row) :
    entry (step p q i v xs) 0 = (i+p)*entry xs 0 + (q-i)*v := by
  cases xs <;> simp [step,entry]

theorem step_tail (p q i v k : ℕ) (xs : Row) :
    entry (step p q i v xs) (k+1) =
      (i+k+1+p)*entry xs (k+1) + (q-(i+k+1))*entry xs k := by
  induction k generalizing i v xs with
  | zero =>
    cases xs with
    | nil => simp [step,entry]
    | cons x xs => simp only [step, Nat.add_zero]; exact step_head p q (i+1) x xs
  | succ k ih =>
    cases xs with
    | nil => simp [step,entry]
    | cons x xs =>
      rw [step, show i+(k+1)+1=i+1+k+1 by omega]
      exact ih (i+1) x xs

def Supported (xs : Row) (q : ℕ) : Prop := ∀ k, q ≤ k → entry xs k = 0

theorem step_support {xs : Row} {q : ℕ} (h : Supported xs q) (p : ℕ) :
    Supported (step p q 0 0 xs) q := by
  intro k hk
  cases k with
  | zero => simp [step_head,h 0 hk]
  | succ k =>
    rw [step_tail, h _ hk, Nat.sub_eq_zero_of_le (by omega : q ≤ 0+k+1)]
    simp

theorem step_q {xs : Row} {q : ℕ} (h : Supported xs q) (p k : ℕ) :
    C (step p q 0 0 xs) k =
    (k+p:ℚ)*C xs k + ((q:ℚ)-k)*shift (C xs) k := by
  cases k with
  | zero => simp [C,step_head,shift]
  | succ k =>
    simp only [C,step_tail, Nat.zero_add, shift]
    by_cases hk : k+1 ≤ q
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk]
      push_cast
      rfl
    · rw [h k (by omega)]
      push_cast
      ring

theorem euler_support (n : ℕ) : Supported (euler n) n := by
  induction n with
  | zero => intro k _; simp [entry,euler]
  | succ n ih =>
    cases n with
    | zero =>
      intro k hk
      simp [entry, List.getElem?_eq_none (show (euler 1).length ≤ k by simpa [euler])]
    | succ n =>
      rw [euler]
      exact step_support (fun k hk => ih k (by omega)) 1

theorem euler_ident (n : ℕ) (hn : 1 ≤ n) : C (euler n) = eulerSeries n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      funext k
      cases k with
      | zero => norm_num [C,entry,euler,eulerSeries,diff,shift]
      | succ k =>
        unfold C
        rw [euler_support 1 _ (by omega)]
        cases k <;> simp [eulerSeries,diff,shift]
    | succ n =>
      have hp : Supported (euler (n+1)) (n+2) :=
        fun k hk => euler_support _ k (by omega)
      funext k
      rw [euler, step_q hp, ih (by omega)]
      have hx : (fun m : ℕ => ((m:ℚ)+1)^(n+2)) =
          indexMul 1 (fun m => ((m:ℚ)+1)^(n+1)) := by
        funext m; simp only [indexMul, pow_succ, Nat.cast_one]; ring
      unfold eulerSeries
      rw [hx, diff_step]
      push_cast
      ring
end BondCheck
