import BondCheck.Proposition4
import BondCheck.Inner

namespace BondCheck

/-- The loss bound in (13) with the ordinary binomial coefficient. -/
def D (n a k : ℕ) : ℕ :=
  let h := min k (n-1-k)
  2*((h+1)^(n-a-2)*(h+a+2-(if k=h then 1 else 0)).choose (a+2)
     + a*(n+2*h-1).choose n)

theorem loss_eq (n a k : ℕ) : loss n a k = D n a k := by
  simp [D,loss,binom_eq]

theorem outer_lengths {n a c : ℕ} (ho : n=a+c+1) (h : rowTest a c = true) :
    (outer n a c).length = n ∧ (T a c).length = n := by
  simp only [rowTest, ← ho, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,ht⟩,_⟩,_⟩,_⟩ := h
  exact ⟨by simp [outer,he,ht], ht⟩

theorem outer_eq {n a c : ℕ} (ha : 1 ≤ a) (hc : 2 ≤ c)
    (ho : n=a+c+1) (hn : n≤127)
    (hd : (T a c).all (fun t => decide (t % fact (c+1) = 0)) = true)
    (i : ℕ) (hi : i<n) :
    (entry (outer n a c) i : ℚ) = corrected n [a] i := by
  have ⟨len,ht⟩ := outer_lengths ho (row_valid a c ha hc (by omega))
  have hs : Admissible n [a] := by
    intro b h
    simp only [List.mem_singleton] at h
    subst b
    omega
  have pos := (proposition4 n [a] (by omega) hn hs (by simp; omega)).1 i hi
  have ht' : i < (T a c).length := by omega
  have dvd := Nat.dvd_of_mod_eq_zero (of_decide_eq_true
    (List.all_eq_true.mp hd _ (List.getElem_mem ht')))
  have divEq : R a c i = (((T a c)[i] / fact (c+1) : ℕ) : ℚ) := by
    unfold R
    rw [entry_at ht', div_eq_iff (by exact_mod_cast (Nat.factorial_ne_zero (c+1)))]
    rw [← fact_eq, ← Nat.cast_mul, Nat.div_mul_cancel dvd]
  rw [corrected_eq (by omega) _ hs] at pos ⊢
  simp only [H, corrections, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, show n-1-a=c by omega, divEq, E] at pos ⊢
  have he : i < (euler n).length := by
    simp only [outer,List.length_zipWith] at len
    omega
  rw [entry_at he] at pos ⊢
  have pos' := sub_pos.mp pos
  have le : 2*((T a c)[i]/fact (c+1)) ≤ (euler n)[i] := by exact_mod_cast pos'.le
  rw [entry_at (show i < (outer n a c).length by omega)]
  simp only [outer, List.getElem_zipWith, Nat.cast_sub le,Nat.cast_mul, Nat.cast_ofNat]

theorem large_bounds (n a d : ℕ) (ho : n=a+d+2)
    (hd : 2 ≤ d) (ha : d ≤ a+1) (hl : 10 ≤ n) (hn : n ≤ 127)
    (k : ℕ) (hk : k+2<n) :
    (D n a (k+1) : ℚ) < corrected n [a] (k+1) ∧
    corrected n [a] k * corrected n [a] (k+2) <
      (corrected n [a] (k+1) - D n a (k+1))^2 := by
  have h := row_valid a (d+1) (by omega) (by omega) (by omega)
  have he : n=a+(d+1)+1 := by omega
  have len := (outer_lengths he h).1
  simp only [rowTest, ← he, Bool.and_eq_true] at h
  have hb : boundary n a (d+1) = true := by
    simpa only [if_pos (show 10 ≤ n ∧ 3 ≤ d+1 ∧ d+1 ≤ a+2 by omega)] using h.2
  simp only [boundary,Bool.and_eq_true] at hb
  have w := windows_at hb.2 k (by simp [len,hk])
  simp only [List.getElem_zip, List.getElem_range, loss_eq, Bool.and_eq_true,
    decide_eq_true_eq] at w
  have hOuter := outer_eq (by omega : 1 ≤ a) (by omega : 2 ≤ d+1) he hn hb.1
  rw [← hOuter k (by omega), ← hOuter (k+1) (by omega), ← hOuter (k+2) hk]
  rw [entry_at (by omega : k < (outer n a (d+1)).length),
      entry_at (by omega : k+1 < (outer n a (d+1)).length),
      entry_at (by omega : k+2 < (outer n a (d+1)).length)]
  constructor
  · exact_mod_cast w.1
  · rw [← Nat.cast_sub w.1.le, pow_two]
    exact_mod_cast w.2

theorem small_bounds (n a d : ℕ) (ho : n=a+d+2)
    (hd : 2 ≤ d) (ha : d ≤ a+1) (hn : n ≤ 9)
    (k : ℕ) (hk : k+2<n) :
    (0:ℚ) < entry (lower a d) (k+1) ∧
    corrected n [a] k * corrected n [a] (k+2) <
      (entry (lower a d) (k+1) : ℚ)^2 := by
  have h := small_valid a d hd ha (by omega)
  simp only [innerTest, ← ho, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hp,hl⟩,_⟩,_⟩,hdiv⟩,hpos⟩,hw⟩ := h
  have hOuter := outer_eq (by omega : 1 ≤ a) (by omega : 2 ≤ d+1)
    (by omega : n=a+(d+1)+1) (by omega) hdiv
  have p := List.all_eq_true.mp hpos _ (List.getElem_mem
    (show k+1 < ((lower a d).zip (outer n a (d+1))).length by simp [hp, hl]; omega))
  simp only [List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at p
  have w := of_decide_eq_true (windows_at hw k (by simp [hp,hl,hk]))
  simp only [List.getElem_zip] at w
  rw [← hOuter k (by omega), ← hOuter (k+2) hk]
  rw [entry_at (by omega : k+1 < (lower a d).length),
      entry_at (by omega : k < (outer n a (d+1)).length),
      entry_at (by omega : k+2 < (outer n a (d+1)).length), pow_two]
  constructor
  · exact_mod_cast p.1
  · exact_mod_cast w

/-- Coefficientwise implication used in the finite part of Proposition 6.
The geometric bounds on s are hypotheses. The conclusion concerns indices
0 through n-1. For the polytope application, Ehrhart theory supplies the
degree bound separately. -/
theorem interval_strict (n a d : ℕ) (ho : n=a+d+2)
    (hd : 2 ≤ d) (ha : d ≤ a+1) (hn : n ≤ 127) (s : SeqQ)
    (ends : s 0 = 1 ∧ s (n-1) = 1)
    (upper : ∀ k, k<n → s k ≤ corrected n [a] k)
    (lo : ∀ k, k+2<n →
      (if n ≤ 9 then (entry (lower a d) (k+1) : ℚ)
       else corrected n [a] (k+1) - D n a (k+1)) ≤ s (k+1)) :
    StrictLC n s := by
  have mid (k : ℕ) (hk : k+2<n) : 0 < s (k+1) ∧
      corrected n [a] k * corrected n [a] (k+2) < s (k+1)^2 := by
    have h := lo k hk
    split at h
    · have ⟨p,q⟩ := small_bounds n a d ho hd ha (by omega) k hk
      exact ⟨lt_of_lt_of_le p h, lt_of_lt_of_le q (pow_le_pow_left₀ p.le h 2)⟩
    · have ⟨p,q⟩ := large_bounds n a d ho hd ha (by omega) hn k hk
      have hp := sub_pos.mpr p
      exact ⟨lt_of_lt_of_le hp h, lt_of_lt_of_le q (pow_le_pow_left₀ hp.le h 2)⟩
  have pos (k : ℕ) (hk : k<n) : 0 < s k := by
    by_cases h : k = 0
    · rw [h,ends.1]; norm_num
    by_cases h' : k = n-1
    · rw [h',ends.2]; norm_num
    have t := (mid (k-1) (by omega)).1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at t
  refine ⟨pos, fun k hk => ?_⟩
  rw [← pow_two]
  exact lt_of_le_of_lt (mul_le_mul (upper k (by omega)) (upper (k+2) hk)
    (pos (k+2) hk).le ((pos k (by omega)).le.trans (upper k (by omega)))) (mid k hk).2
end BondCheck
