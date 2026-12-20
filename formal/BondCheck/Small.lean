import BondCheck.Rows
/-! The small inner numerators. Count rejected normalized classes, keeping
the fractional shift scaled by a. See SMALL.md for the grouping argument. -/
namespace BondCheck

/-- Number of ordered r-tuples from 0,...,cap with sum z. -/
def ways (cap r z : Nat) : Nat :=
  let term := fun i =>
    binom r i * binom (z-i*(cap+1)+r-1) (r-1)
  let terms := List.range (min r (z/(cap+1))+1)
  (terms.map fun i => if i%2=0 then term i else 0).sum -
  (terms.map fun i => if i%2=1 then term i else 0).sum

/-- Subtract tuples with all coordinates positive. -/
def withZero (a cap z : Nat) : Nat :=
  ways cap a z - (if a ≤ z ∧ 0 < cap then ways (cap-1) a (z-a) else 0)

def ceilDiv (x y : Nat) := (x+y-1)/y

/-- For U ≥ t, all outside sums V below this threshold fail.
Use the maximal scaled shift before imposing the outside cap. -/
def threshold (a d t A m L U : Nat) : Nat :=
  let s := min (a*(m-A)) (min (a*L) (U-t))
  let v₁ := ceilDiv (a*t - (a*L+(d-1)*s)) a
  let v₃ := if a = 1 then 0 else ceilDiv (a*a*t - (a*U+(a*d-d-a)*s)) (a*(a-1))
  max v₁ v₃

def rejectAt (a d t A m L z : Nat) : Nat :=
  let U := a*L+z
  if U<t then 0 else
    let v := threshold a d t A m L U
    if v=0 then 0 else
      withZero a (m-L) z * binom (v+d-1) d -
        (if t<A then withZero a (m-L-1) z * binom (v-1) d else 0)

def reject (a d m t : Nat) : Nat :=
  let low := binom (t+a-1) a * ((m-t+1)*(m+1)^d - (m-t)*m^d)
  low + ((List.range (m-t+1)).map fun B =>
    ((List.range t).map fun L =>
      ((List.range (a*(m-L)+1)).map fun z => rejectAt a d t (B+t) m L z).sum).sum).sum

def innerCount (a d m : Nat) : Nat :=
  let n := a+d+2
  (m+1)^n - m^n - 2*((List.range m).map fun i => reject a d m (i+1)).sum

/-- Explicit extraction of numerator coefficients, with signed arithmetic. -/
def innerCoeff (a d k : Nat) : Int :=
  ((List.range (k+1)).map fun j =>
    (-1:Int)^j * (binom (a+d+2) j : Int) * (innerCount a d (k-j) : Int)).sum
end BondCheck
