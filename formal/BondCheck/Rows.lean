import Init

/-! Executable definitions for §§3.1, 5.1. All arithmetic here is natural-number
arithmetic. The positivity tests exclude truncation in positive differences.
Kernel reduction needs no generated coefficient files. -/
namespace BondCheck

abbrev Row := List Nat

/-- k-th output: (k+p) x[k] + (q-k) x[k-1], with zero padding. -/
def step (p q k prev : Nat) : Row → Row
  | [] => [(q-k)*prev]
  | x::xs => ((k+p)*x+(q-k)*prev) :: step p q (k+1) x xs

def euler : Nat → Row
  | 0 => []
  | 1 => [1]
  | n+2 => step 1 (n+2) 0 0 (euler (n+1))

def F (b : Nat) : Nat → Row
  | 0 => euler b
  | j+1 => step j (b+1) 0 0 (F b j)

def T (b c : Nat) : Row :=
  step c (b+c+2) 0 0 (F b c)

def fact : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*fact j

def binom (n k : Nat) : Nat :=
  if k ≤ n then fact n / (fact k * fact (n-k)) else 0

def windows {α : Type} (xs : List α) (p : α → α → α → Bool) : Bool :=
  (xs.zip (xs.tail.zip xs.tail.tail)).all fun z => p z.1 z.2.1 z.2.2

/-- Paired base and scaled corrected coefficients. -/
def paired (n b c : Nat) : List (Nat × Nat) :=
  let D := (b+1)*fact (c+1)
  List.zipWith (fun e t => (e, D*e - 2*n*t)) (euler n) (T b c)

/-- Both inequalities of (6), with common positive factors cancelled. -/
def neighbors (l m r : Nat × Nat) : Bool :=
  decide (l.2*l.2*r.1 < m.2*m.2*l.1) &&
  decide (r.2*r.2*l.1 < m.2*m.2*r.1)

def outer (n b c : Nat) : Row :=
  List.zipWith (fun e t => e - 2*(t / fact (c+1))) (euler n) (T b c)

def loss (n a k : Nat) : Nat :=
  let h := min k (n-1-k)
  2*((h+1)^(n-a-2) * binom (h+a+2-(if k=h then 1 else 0)) (a+2)
     + a*binom (n+2*h-1) n)

def boundary (n b c : Nat) : Bool :=
  let p := outer n b c
  (T b c).all (fun t => decide (t % fact (c+1) = 0)) &&
  windows ((List.range n).zip p) (fun l m r =>
    let D := loss n b m.1
    decide (D < m.2) && decide (l.2*r.2 < (m.2-D)*(m.2-D)))

def rowTest (b c : Nat) : Bool :=
  let n := b+c+1
  let xs := paired n b c
  decide ((euler n).length = n) && decide ((T b c).length = n) &&
  xs.all (fun z => decide (0 < z.2)) && windows xs neighbors &&
  (if 10 ≤ n ∧ 3 ≤ c ∧ c ≤ b+2 then boundary n b c else true)

def baseTest (n : Nat) : Bool :=
  decide ((euler n).length = n) && (euler n).all (fun e => decide (0 < e)) &&
  windows (euler n) (fun l m r => decide (l*r < m*m))

/-- A half-open interval of outside counts at a fixed number of leaves. -/
def chunk (b lo hi : Nat) : Bool :=
  (List.range (hi-lo)).all fun j => rowTest b (lo+j)

end BondCheck
