import D6Short565Coeff
namespace D6Short565Checks
open D6Short565Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_21:j0I 21=J0 21:=by rw [j0_sparse];decide +kernel
#print axioms j0_21
theorem j1_21:j1I 21=J1 21:=by rw [j1_sparse];decide +kernel
#print axioms j1_21
theorem cross21 (j:Fin 54):shortL 21 j.val=shortR 21 j.val:=by revert j;decide +kernel
#print axioms cross21
end D6Short565Checks
