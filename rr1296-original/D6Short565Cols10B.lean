import D6Short565Coeff
namespace D6Short565Checks
open D6Short565Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_12:j0I 12=J0 12:=by rw [j0_sparse];decide +kernel
#print axioms j0_12
theorem j1_12:j1I 12=J1 12:=by rw [j1_sparse];decide +kernel
#print axioms j1_12
theorem cross12 (j:Fin 54):shortL 12 j.val=shortR 12 j.val:=by revert j;decide +kernel
#print axioms cross12
end D6Short565Checks
