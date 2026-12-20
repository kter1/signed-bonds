import BondCheck.Rows

namespace BondCheck

-- Add weight*t^degree*xs to a length-n accumulator. All shifts are ≤ 3.
def addTerm (base xs : Row) (weight degree : Nat) : Row :=
  List.zipWith (fun x y => x + weight*y) base (List.replicate degree 0 ++ xs ++ [0,0,0])

-- A nonnegative rearrangement of the two formulas in (9).
def short (b c : Nat) : Bool :=
  let n := b+c+1
  let a := euler n
  let t := T b c
  let v := euler (n-1)
  let w := euler (n-2)
  let z := euler (n-3)
  let common := addTerm (addTerm t w 1 0) w 1 2
  if c=2 then decide (addTerm common w 4 1 = a)
  else
    let lhs := addTerm (addTerm (addTerm (addTerm common w 10 1) v 2 1) z 2 0) z 6 1
    let rhs := addTerm (addTerm (addTerm a v 2 0) z 6 2) z 2 3
    decide (lhs = rhs)

def baseChunk (lo hi : Nat) : Bool :=
  (List.range (hi-lo)).all fun i =>
    let n := lo+i
    baseTest n && short (n-3) 2 && (if n ≥ 5 then short (n-4) 3 else true)

def Extras (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi →
    baseTest n = true ∧ short (n-3) 2 = true ∧ (5 ≤ n → short (n-4) 3 = true)

theorem baseChunk_ok {lo hi : Nat} (h : baseChunk lo hi = true) : Extras lo hi := by
  intro n h₁ h₂
  have a := List.all_eq_true.mp h (n-lo) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le h₁, Bool.and_eq_true] at a
  exact ⟨a.1.1,a.1.2,fun hn => by simpa [hn] using a.2⟩

theorem extras_join {l m u : Nat} (a : Extras l m) (b : Extras m u) : Extras l u := by
  intro n hn hn'
  by_cases t : n < m
  · exact a n hn t
  · exact b n (by omega) hn'

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
private theorem raw4 : baseChunk 4 12 = true := by decide +kernel
private theorem raw12 : baseChunk 12 20 = true := by decide +kernel
private theorem raw20 : baseChunk 20 28 = true := by decide +kernel
private theorem raw28 : baseChunk 28 36 = true := by decide +kernel
private theorem raw36 : baseChunk 36 44 = true := by decide +kernel
private theorem raw44 : baseChunk 44 52 = true := by decide +kernel
private theorem raw52 : baseChunk 52 60 = true := by decide +kernel
private theorem raw60 : baseChunk 60 68 = true := by decide +kernel
private theorem raw68 : baseChunk 68 76 = true := by decide +kernel
private theorem raw76 : baseChunk 76 84 = true := by decide +kernel
private theorem raw84 : baseChunk 84 92 = true := by decide +kernel
private theorem raw92 : baseChunk 92 100 = true := by decide +kernel
private theorem raw100 : baseChunk 100 108 = true := by decide +kernel
private theorem raw108 : baseChunk 108 116 = true := by decide +kernel
private theorem raw116 : baseChunk 116 124 = true := by decide +kernel
private theorem raw124 : baseChunk 124 128 = true := by decide +kernel

theorem extras : Extras 4 128 :=
  (extras_join (extras_join (extras_join (extras_join (baseChunk_ok raw4) (baseChunk_ok raw12)) (extras_join (baseChunk_ok raw20) (baseChunk_ok raw28))) (extras_join (extras_join (baseChunk_ok raw36) (baseChunk_ok raw44)) (extras_join (baseChunk_ok raw52) (baseChunk_ok raw60)))) (extras_join (extras_join (extras_join (baseChunk_ok raw68) (baseChunk_ok raw76)) (extras_join (baseChunk_ok raw84) (baseChunk_ok raw92))) (extras_join (extras_join (baseChunk_ok raw100) (baseChunk_ok raw108)) (extras_join (baseChunk_ok raw116) (baseChunk_ok raw124)))))

end BondCheck
