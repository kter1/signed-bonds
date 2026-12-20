import BondCheck.Batches.B001
import BondCheck.Batches.B005
import BondCheck.Batches.B009
import BondCheck.Batches.B013
import BondCheck.Batches.B017
import BondCheck.Batches.B021
import BondCheck.Batches.B025
import BondCheck.Batches.B029
import BondCheck.Batches.B033
import BondCheck.Batches.B037
import BondCheck.Batches.B041
import BondCheck.Batches.B045
import BondCheck.Batches.B049
import BondCheck.Batches.B053
import BondCheck.Batches.B057
import BondCheck.Batches.B061
import BondCheck.Batches.B065
import BondCheck.Batches.B069
import BondCheck.Batches.B073
import BondCheck.Batches.B077
import BondCheck.Batches.B081
import BondCheck.Batches.B085
import BondCheck.Batches.B089
import BondCheck.Batches.B093
import BondCheck.Batches.B097
import BondCheck.Batches.B101
import BondCheck.Batches.B105
import BondCheck.Batches.B109
import BondCheck.Batches.B113
import BondCheck.Batches.B117
import BondCheck.Batches.B121

namespace BondCheck

theorem complete : Block 1 125 :=
  (appendBlock (appendBlock (appendBlock (appendBlock block1 (appendBlock block5 block9)) (appendBlock (appendBlock block13 block17) (appendBlock block21 block25))) (appendBlock (appendBlock (appendBlock block29 block33) (appendBlock block37 block41)) (appendBlock (appendBlock block45 block49) (appendBlock block53 block57)))) (appendBlock (appendBlock (appendBlock (appendBlock block61 block65) (appendBlock block69 block73)) (appendBlock (appendBlock block77 block81) (appendBlock block85 block89))) (appendBlock (appendBlock (appendBlock block93 block97) (appendBlock block101 block105)) (appendBlock (appendBlock block109 block113) (appendBlock block117 block121)))))

theorem row_valid (b c : Nat) (hb : 1 ≤ b) (hc : 2 ≤ c) (hn : b+c+1 ≤ 127) :
    rowTest b c = true := complete b hb (by omega) c hc (by omega)

end BondCheck
