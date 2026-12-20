import BondCheck.Sound

namespace BondCheck

variable {n : ℕ} {e x y : SeqQ}

private theorem mixed {a b c d u v : ℚ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hu : 0<u) (hv : 0<v)
    (x : a*a*u < b*b*v) (y : c*c*u < d*d*v) :
    a*c*u < b*d*v := by
  apply (mul_self_lt_mul_self_iff (by positivity) (by positivity)).mpr
  calc
    _ = (a*a*u)*(c*c*u) := by ring
    _ < (b*b*v)*(d*d*v) := mul_lt_mul x (le_of_lt y) (by positivity) (by positivity)
    _ = _ := by ring

private theorem mixAdd {a b c d u v : ℚ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hu : 0<u) (hv : 0<v)
    (x : a*a*u < b*b*v) (y : c*c*u < d*d*v) :
    (a+c)*(a+c)*u < (b+d)*(b+d)*v := by
  linarith only [x, y, mixed ha hb hc hd hu hv x y]

theorem StrictLC.fits (h : StrictLC n e) : Fits n e e := by
  refine ⟨h.pos, ?_, ?_⟩
  · intro i hi
    have h' := mul_lt_mul_of_pos_right (h.strict i hi) (h.pos i (by omega))
    linarith only [h']
  · intro i hi
    have h' := mul_lt_mul_of_pos_right (h.strict i hi) (h.pos (i+2) hi)
    linarith only [h']

theorem Fits.add (he : StrictLC n e) (hx : Fits n e x) (hy : Fits n e y) :
    Fits n e (fun k => x k + y k) := by
  refine ⟨fun k h => add_pos (hx.pos k h) (hy.pos k h), ?_, ?_⟩
  · intro k h
    exact mixAdd (hx.pos k (by omega)) (hx.pos (k+1) (by omega))
      (hy.pos k (by omega)) (hy.pos (k+1) (by omega))
      (he.pos (k+2) h) (he.pos k (by omega)) (hx.left k h) (hy.left k h)
  · intro k h
    exact mixAdd (hx.pos (k+2) h) (hx.pos (k+1) (by omega))
      (hy.pos (k+2) h) (hy.pos (k+1) (by omega))
      (he.pos k (by omega)) (he.pos (k+2) h) (hx.right k h) (hy.right k h)

theorem Fits.scale (hx : Fits n e x) {t : ℚ} (ht : 0<t) :
    Fits n e (fun k => t * x k) := by
  refine ⟨fun k h => mul_pos ht (hx.pos k h), ?_, ?_⟩
  · intro k h
    linarith only [mul_lt_mul_of_pos_left (hx.left k h) (mul_pos ht ht)]
  · intro k h
    linarith only [mul_lt_mul_of_pos_left (hx.right k h) (mul_pos ht ht)]

theorem Fits.congr (hx : Fits n e x) (hxy : ∀ k, k<n → x k = y k) : Fits n e y := by
  constructor
  · intro k h
    rw [← hxy k h]
    exact hx.pos k h
  · intro k h
    rw [← hxy k (by omega), ← hxy (k+1) (by omega)]
    exact hx.left k h
  · intro k h
    rw [← hxy (k+2) h, ← hxy (k+1) (by omega)]
    exact hx.right k h

theorem Fits.strictLC (he : StrictLC n e) (hx : Fits n e x) : StrictLC n x := by
  refine ⟨hx.pos, ?_⟩
  intro k h
  have ha := he.pos k (by omega)
  have hb := he.pos (k+2) h
  have hu := hx.pos k (by omega)
  have hv := hx.pos (k+1) (by omega)
  have hw := hx.pos (k+2) h
  apply (mul_self_lt_mul_self_iff (by positivity) (by positivity)).mpr
  apply lt_of_mul_lt_mul_right _ (mul_pos ha hb).le
  calc
    _ = (x k * x k * e (k+2)) * (x (k+2)*x (k+2)*e k) := by ring
    _ < (x (k+1)*x (k+1)*e k) * (x (k+1)*x (k+1)*e (k+2)) :=
      mul_lt_mul (hx.left k h) (hx.right k h).le (by positivity) (by positivity)
    _ = _ := by ring

def cost (bs : List ℕ) : ℕ := (bs.map (· + 1)).sum

def corrections (n : ℕ) (bs : List ℕ) (k : ℕ) : ℚ :=
  (bs.map fun b => R b (n-1-b) k).sum

/-- Coefficients of the corrected Eulerian polynomial in Proposition 4. -/
def H (n : ℕ) (bs : List ℕ) (k : ℕ) : ℚ := E n k - 2 * corrections n bs k

def Admissible (n : ℕ) (bs : List ℕ) := ∀ b ∈ bs, 1 ≤ b ∧ b+3 ≤ n

theorem mix (he : StrictLC n (E n))
    (test : ∀ b, 1 ≤ b → b+3 ≤ n → rowTest b (n-1-b) = true)
    (bs : List ℕ) (ha : Admissible n bs)
    (r : ℕ) (hr : 0 < r) (hc : cost bs ≤ r) :
    Fits n (E n) (fun k => r * E n k - 2*n*corrections n bs k) := by
  induction bs generalizing r with
  | nil =>
    simpa [corrections] using he.fits.scale (show (0:ℚ) < r by exact_mod_cast hr)
  | cons b bs ih =>
    have ⟨hb,hn⟩ := ha b (by simp)
    have row := from_row (n:=n) (by omega) (test b hb hn)
    have hf : (0:ℚ) < (n-1-b+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have atom : Fits n (E n) (fun k => ((b:ℚ)+1) * E n k - 2*n*R b (n-1-b) k) := by
      apply (row.scale (inv_pos.mpr hf)).congr
      intro k hk
      rw [inv_mul_eq_div]
      exact scaled_correction (by exact_mod_cast row.pos k hk)
    have cost_eq : cost (b::bs) = b+1 + cost bs := by simp [cost]
    rw [cost_eq] at hc
    by_cases hz : r = b+1
    · have hnil : bs = [] := by
        cases bs with
        | nil => rfl
        | cons a as =>
          have : cost (a::as) = a+1+cost as := by simp [cost]
          omega
      subst bs
      subst r
      simpa [corrections] using atom
    · have rest := ih (fun a h => ha a (by simp [h])) (r-(b+1)) (by omega) (by omega)
      apply (Fits.add he atom rest).congr
      intro k _
      simp only [corrections, List.map_cons, List.sum_cons, Nat.cast_sub (by omega : b+1 ≤ r)]
      push_cast
      ring

theorem mixture_strict (he : StrictLC n (E n)) (hn : 0 < n)
    (test : ∀ b, 1 ≤ b → b+3 ≤ n → rowTest b (n-1-b) = true)
    (bs : List ℕ) (ha : Admissible n bs) (hc : cost bs ≤ n) :
    StrictLC n (H n bs) := by
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  apply Fits.strictLC he
  apply ((mix he test bs ha n hn hc).scale (inv_pos.mpr hn')).congr
  intro k _
  unfold H
  field_simp

end BondCheck
