import BondCheck.Small

/-! Optional readout for comparison with the original Python code. No proof
module imports this program or reads its output. -/
open BondCheck

def emit (tag : String) (xs : Row) : IO Unit :=
  IO.println (tag ++ " " ++ String.intercalate " " (xs.map toString))

def main : IO Unit := do
  for n in [4:128] do
    emit "E" (euler n)
    for b in [1:n-2] do
      let c := n-b-1
      emit "T" (T b c)
      if 3 ≤ c ∧ c ≤ b+2 then
        emit "P" (outer n b c)
        if 10 ≤ n then
          emit "D" (((List.range (n-2))).map fun i => loss n b (i+1))
        else
          emit "L" ((List.range n).map (innerCount b (c-1)))
