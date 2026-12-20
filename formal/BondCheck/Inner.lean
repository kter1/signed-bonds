import BondCheck.Small

namespace BondCheck

def values (a d : Nat) : Row := (List.range (a+d+2)).map (innerCount a d)

def coefficient (n : Nat) (counts : Row) (k : Nat) : Int :=
  ((List.range (k+1)).map fun j =>
    (-1:Int)^j * (binom n j : Int) * (counts.getD (k-j) 0 : Int)).sum

def lower (a d : Nat) : Row :=
  (List.range (a+d+2)).map fun k => (coefficient (a+d+2) (values a d) k).toNat

def innerTest (a d : Nat) : Bool :=
  let n := a+d+2
  let p := outer n a (d+1)
  let l := lower a d
  let pairs := l.zip p
  decide (p.length = n) && decide (l.length = n) &&
    decide (l.getD 0 0 = 1) && decide (l.getD (n-1) 0 = 1) &&
    (T a (d+1)).all (fun t => decide (t % fact (d+2) = 0)) &&
    pairs.all (fun z => decide (0 < z.1) && decide (z.1 ≤ z.2)) &&
    windows pairs (fun x y z => decide (x.2*z.2 < y.1*y.1))

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

-- The displayed coefficients are checked against the count, not used as its input.
private theorem dilation_1_2_0 : innerCount 1 2 0 = 1 := by decide +kernel
private theorem dilation_1_2_1 : innerCount 1 2 1 = 23 := by decide +kernel
private theorem dilation_1_2_2 : innerCount 1 2 2 = 147 := by decide +kernel
private theorem dilation_1_2_3 : innerCount 1 2 3 = 533 := by decide +kernel
private theorem dilation_1_2_4 : innerCount 1 2 4 = 1421 := by decide +kernel
theorem counts12 : values 1 2 = [1, 23, 147, 533, 1421] := by
  change [innerCount 1 2 0, innerCount 1 2 1, innerCount 1 2 2, innerCount 1 2 3, innerCount 1 2 4] = _
  rw [dilation_1_2_0, dilation_1_2_1, dilation_1_2_2, dilation_1_2_3, dilation_1_2_4]

theorem lower12 : lower 1 2 = [1, 18, 42, 18, 1] := by
  unfold lower
  rw [counts12]
  decide +kernel

theorem small12 : innerTest 1 2 = true := by
  unfold innerTest
  rw [lower12]
  decide +kernel

private theorem dilation_2_2_0 : innerCount 2 2 0 = 1 := by decide +kernel
private theorem dilation_2_2_1 : innerCount 2 2 1 = 51 := by decide +kernel
private theorem dilation_2_2_2 : innerCount 2 2 2 = 545 := by decide +kernel
private theorem dilation_2_2_3 : innerCount 2 2 3 = 2799 := by decide +kernel
private theorem dilation_2_2_4 : innerCount 2 2 4 = 9679 := by decide +kernel
private theorem dilation_2_2_5 : innerCount 2 2 5 = 26231 := by decide +kernel
theorem counts22 : values 2 2 = [1, 51, 545, 2799, 9679, 26231] := by
  change [innerCount 2 2 0, innerCount 2 2 1, innerCount 2 2 2, innerCount 2 2 3, innerCount 2 2 4, innerCount 2 2 5] = _
  rw [dilation_2_2_0, dilation_2_2_1, dilation_2_2_2, dilation_2_2_3, dilation_2_2_4, dilation_2_2_5]

theorem lower22 : lower 2 2 = [1, 45, 254, 274, 55, 1] := by
  unfold lower
  rw [counts22]
  decide +kernel

theorem small22 : innerTest 2 2 = true := by
  unfold innerTest
  rw [lower22]
  decide +kernel

private theorem dilation_2_3_0 : innerCount 2 3 0 = 1 := by decide +kernel
private theorem dilation_2_3_1 : innerCount 2 3 1 = 107 := by decide +kernel
private theorem dilation_2_3_2 : innerCount 2 3 2 = 1761 := by decide +kernel
private theorem dilation_2_3_3 : innerCount 2 3 3 = 12311 := by decide +kernel
private theorem dilation_2_3_4 : innerCount 2 3 4 = 54039 := by decide +kernel
private theorem dilation_2_3_5 : innerCount 2 3 5 = 177773 := by decide +kernel
private theorem dilation_2_3_6 : innerCount 2 3 6 = 481083 := by decide +kernel
theorem counts23 : values 2 3 = [1, 107, 1761, 12311, 54039, 177773, 481083] := by
  change [innerCount 2 3 0, innerCount 2 3 1, innerCount 2 3 2, innerCount 2 3 3, innerCount 2 3 4, innerCount 2 3 5, innerCount 2 3 6] = _
  rw [dilation_2_3_0, dilation_2_3_1, dilation_2_3_2, dilation_2_3_3, dilation_2_3_4, dilation_2_3_5, dilation_2_3_6]

theorem lower23 : lower 2 3 = [1, 100, 1033, 2196, 1133, 120, 1] := by
  unfold lower
  rw [counts23]
  decide +kernel

theorem small23 : innerTest 2 3 = true := by
  unfold innerTest
  rw [lower23]
  decide +kernel

private theorem dilation_3_2_0 : innerCount 3 2 0 = 1 := by decide +kernel
private theorem dilation_3_2_1 : innerCount 3 2 1 = 107 := by decide +kernel
private theorem dilation_3_2_2 : innerCount 3 2 2 = 1779 := by decide +kernel
private theorem dilation_3_2_3 : innerCount 3 2 3 = 12487 := by decide +kernel
private theorem dilation_3_2_4 : innerCount 3 2 4 = 54909 := by decide +kernel
private theorem dilation_3_2_5 : innerCount 3 2 5 = 180797 := by decide +kernel
private theorem dilation_3_2_6 : innerCount 3 2 6 = 489511 := by decide +kernel
theorem counts32 : values 3 2 = [1, 107, 1779, 12487, 54909, 180797, 489511] := by
  change [innerCount 3 2 0, innerCount 3 2 1, innerCount 3 2 2, innerCount 3 2 3, innerCount 3 2 4, innerCount 3 2 5, innerCount 3 2 6] = _
  rw [dilation_3_2_0, dilation_3_2_1, dilation_3_2_2, dilation_3_2_3, dilation_3_2_4, dilation_3_2_5, dilation_3_2_6]

theorem lower32 : lower 3 2 = [1, 100, 1051, 2246, 1149, 120, 1] := by
  unfold lower
  rw [counts32]
  decide +kernel

theorem small32 : innerTest 3 2 = true := by
  unfold innerTest
  rw [lower32]
  decide +kernel

private theorem dilation_3_3_0 : innerCount 3 3 0 = 1 := by decide +kernel
private theorem dilation_3_3_1 : innerCount 3 3 1 = 227 := by decide +kernel
private theorem dilation_3_3_2 : innerCount 3 3 2 = 5785 := by decide +kernel
private theorem dilation_3_3_3 : innerCount 3 3 3 = 55061 := by decide +kernel
private theorem dilation_3_3_4 : innerCount 3 3 4 = 306561 := by decide +kernel
private theorem dilation_3_3_5 : innerCount 3 3 5 = 1223185 := by decide +kernel
private theorem dilation_3_3_6 : innerCount 3 3 6 = 3893169 := by decide +kernel
private theorem dilation_3_3_7 : innerCount 3 3 7 = 10526931 := by decide +kernel
theorem counts33 : values 3 3 = [1, 227, 5785, 55061, 306561, 1223185, 3893169, 10526931] := by
  change [innerCount 3 3 0, innerCount 3 3 1, innerCount 3 3 2, innerCount 3 3 3, innerCount 3 3 4, innerCount 3 3 5, innerCount 3 3 6, innerCount 3 3 7] = _
  rw [dilation_3_3_0, dilation_3_3_1, dilation_3_3_2, dilation_3_3_3, dilation_3_3_4, dilation_3_3_5, dilation_3_3_6, dilation_3_3_7]

theorem lower33 : lower 3 3 = [1, 219, 3997, 15081, 15411, 4279, 247, 1] := by
  unfold lower
  rw [counts33]
  decide +kernel

theorem small33 : innerTest 3 3 = true := by
  unfold innerTest
  rw [lower33]
  decide +kernel

private theorem dilation_4_2_0 : innerCount 4 2 0 = 1 := by decide +kernel
private theorem dilation_4_2_1 : innerCount 4 2 1 = 219 := by decide +kernel
private theorem dilation_4_2_2 : innerCount 4 2 2 = 5537 := by decide +kernel
private theorem dilation_4_2_3 : innerCount 4 2 3 = 52603 := by decide +kernel
private theorem dilation_4_2_4 : innerCount 4 2 4 = 292755 := by decide +kernel
private theorem dilation_4_2_5 : innerCount 4 2 5 = 1168113 := by decide +kernel
private theorem dilation_4_2_6 : innerCount 4 2 6 = 3718425 := by decide +kernel
private theorem dilation_4_2_7 : innerCount 4 2 7 = 10056255 := by decide +kernel
theorem counts42 : values 4 2 = [1, 219, 5537, 52603, 292755, 1168113, 3718425, 10056255] := by
  change [innerCount 4 2 0, innerCount 4 2 1, innerCount 4 2 2, innerCount 4 2 3, innerCount 4 2 4, innerCount 4 2 5, innerCount 4 2 6, innerCount 4 2 7] = _
  rw [dilation_4_2_0, dilation_4_2_1, dilation_4_2_2, dilation_4_2_3, dilation_4_2_4, dilation_4_2_5, dilation_4_2_6, dilation_4_2_7]

theorem lower42 : lower 4 2 = [1, 211, 3813, 14383, 14773, 4159, 247, 1] := by
  unfold lower
  rw [counts42]
  decide +kernel

theorem small42 : innerTest 4 2 = true := by
  unfold innerTest
  rw [lower42]
  decide +kernel

private theorem dilation_3_4_0 : innerCount 3 4 0 = 1 := by decide +kernel
private theorem dilation_3_4_1 : innerCount 3 4 1 = 467 := by decide +kernel
private theorem dilation_3_4_2 : innerCount 3 4 2 = 17987 := by decide +kernel
private theorem dilation_3_4_3 : innerCount 3 4 3 = 230655 := by decide +kernel
private theorem dilation_3_4_4 : innerCount 3 4 4 = 1621157 := by decide +kernel
private theorem dilation_3_4_5 : innerCount 3 4 5 = 7826719 := by decide +kernel
private theorem dilation_3_4_6 : innerCount 3 4 6 = 29260841 := by decide +kernel
private theorem dilation_3_4_7 : innerCount 3 4 7 = 90928015 := by decide +kernel
private theorem dilation_3_4_8 : innerCount 3 4 8 = 245708899 := by decide +kernel
theorem counts34 : values 3 4 = [1, 467, 17987, 230655, 1621157, 7826719, 29260841, 90928015, 245708899] := by
  change [innerCount 3 4 0, innerCount 3 4 1, innerCount 3 4 2, innerCount 3 4 3, innerCount 3 4 4, innerCount 3 4 5, innerCount 3 4 6, innerCount 3 4 7, innerCount 3 4 8] = _
  rw [dilation_3_4_0, dilation_3_4_1, dilation_3_4_2, dilation_3_4_3, dilation_3_4_4, dilation_3_4_5, dilation_3_4_6, dilation_3_4_7, dilation_3_4_8]

theorem lower34 : lower 3 4 = [1, 458, 13820, 85500, 153692, 87694, 14606, 502, 1] := by
  unfold lower
  rw [counts34]
  decide +kernel

theorem small34 : innerTest 3 4 = true := by
  unfold innerTest
  rw [lower34]
  decide +kernel

private theorem dilation_4_3_0 : innerCount 4 3 0 = 1 := by decide +kernel
private theorem dilation_4_3_1 : innerCount 4 3 1 = 467 := by decide +kernel
private theorem dilation_4_3_2 : innerCount 4 3 2 = 18037 := by decide +kernel
private theorem dilation_4_3_3 : innerCount 4 3 3 = 231537 := by decide +kernel
private theorem dilation_4_3_4 : innerCount 4 3 4 = 1627921 := by decide +kernel
private theorem dilation_4_3_5 : innerCount 4 3 5 = 7860205 := by decide +kernel
private theorem dilation_4_3_6 : innerCount 4 3 6 = 29386499 := by decide +kernel
private theorem dilation_4_3_7 : innerCount 4 3 7 = 91316785 := by decide +kernel
private theorem dilation_4_3_8 : innerCount 4 3 8 = 246751633 := by decide +kernel
theorem counts43 : values 4 3 = [1, 467, 18037, 231537, 1627921, 7860205, 29386499, 91316785, 246751633] := by
  change [innerCount 4 3 0, innerCount 4 3 1, innerCount 4 3 2, innerCount 4 3 3, innerCount 4 3 4, innerCount 4 3 5, innerCount 4 3 6, innerCount 4 3 7, innerCount 4 3 8] = _
  rw [dilation_4_3_0, dilation_4_3_1, dilation_4_3_2, dilation_4_3_3, dilation_4_3_4, dilation_4_3_5, dilation_4_3_6, dilation_4_3_7, dilation_4_3_8]

theorem lower43 : lower 4 3 = [1, 458, 13870, 85932, 154318, 87856, 14606, 502, 1] := by
  unfold lower
  rw [counts43]
  decide +kernel

theorem small43 : innerTest 4 3 = true := by
  unfold innerTest
  rw [lower43]
  decide +kernel

private theorem dilation_5_2_0 : innerCount 5 2 0 = 1 := by decide +kernel
private theorem dilation_5_2_1 : innerCount 5 2 1 = 443 := by decide +kernel
private theorem dilation_5_2_2 : innerCount 5 2 2 = 16899 := by decide +kernel
private theorem dilation_5_2_3 : innerCount 5 2 3 = 216547 := by decide +kernel
private theorem dilation_5_2_4 : innerCount 5 2 4 = 1523025 := by decide +kernel
private theorem dilation_5_2_5 : innerCount 5 2 5 = 7359151 := by decide +kernel
private theorem dilation_5_2_6 : innerCount 5 2 6 = 27534053 := by decide +kernel
private theorem dilation_5_2_7 : innerCount 5 2 7 = 85618819 := by decide +kernel
private theorem dilation_5_2_8 : innerCount 5 2 8 = 231492343 := by decide +kernel
theorem counts52 : values 5 2 = [1, 443, 16899, 216547, 1523025, 7359151, 27534053, 85618819, 231492343] := by
  change [innerCount 5 2 0, innerCount 5 2 1, innerCount 5 2 2, innerCount 5 2 3, innerCount 5 2 4, innerCount 5 2 5, innerCount 5 2 6, innerCount 5 2 7, innerCount 5 2 8] = _
  rw [dilation_5_2_0, dilation_5_2_1, dilation_5_2_2, dilation_5_2_3, dilation_5_2_4, dilation_5_2_5, dilation_5_2_6, dilation_5_2_7, dilation_5_2_8]

theorem lower52 : lower 5 2 = [1, 434, 12948, 80320, 145380, 83794, 14186, 502, 1] := by
  unfold lower
  rw [counts52]
  decide +kernel

theorem small52 : innerTest 5 2 = true := by
  unfold innerTest
  rw [lower52]
  decide +kernel

theorem small_valid (a d : Nat) (hd : 2 ≤ d) (ha : d ≤ a+1)
    (hn : a+d+2 ≤ 9) : innerTest a d = true := by
  have cases : (a = 1 ∧ d = 2) ∨
      (a = 2 ∧ d = 2) ∨
      (a = 2 ∧ d = 3) ∨
      (a = 3 ∧ d = 2) ∨
      (a = 3 ∧ d = 3) ∨
      (a = 4 ∧ d = 2) ∨
      (a = 3 ∧ d = 4) ∨
      (a = 4 ∧ d = 3) ∨
      (a = 5 ∧ d = 2) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact small12
  · exact small22
  · exact small23
  · exact small32
  · exact small33
  · exact small42
  · exact small34
  · exact small43
  · exact small52

end BondCheck
