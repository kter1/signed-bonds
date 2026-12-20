import BondCheck.Rows

namespace BondCheck

def Interval (b lo hi : Nat) : Prop :=
  ∀ c, lo ≤ c → c < hi → rowTest b c = true

theorem checked {b lo hi : Nat} (h : chunk b lo hi = true) : Interval b lo hi := by
  intro c h₁ h₂
  have t := List.all_eq_true.mp h (c-lo) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le h₁] using t

theorem join {b lo mid hi : Nat} (x : Interval b lo mid) (y : Interval b mid hi) :
    Interval b lo hi := by
  intro c h₁ h₂
  by_cases h : c < mid
  · exact x c h₁ h
  · exact y c (by omega) h₂

def Block (lo hi : Nat) : Prop :=
  ∀ b, lo ≤ b → b < hi → Interval b 2 (127-b)

theorem single {b : Nat} (x : Interval b 2 (127-b)) : Block b (b+1) := by
  intro a h h'
  have e : a = b := by omega
  exact e.symm ▸ x

theorem appendBlock {lo mid hi : Nat} (x : Block lo mid) (y : Block mid hi) :
    Block lo hi := by
  intro b h₁ h₂
  by_cases h : b < mid
  · exact x b h₁ h
  · exact y b (by omega) h₂
end BondCheck
