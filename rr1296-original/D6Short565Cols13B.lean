import D6Short565Coeff
namespace D6Short565Checks
open D6Short565Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_15:j0I 15=J0 15:=by rw [j0_sparse];decide +kernel
#print axioms j0_15
theorem j1_15:j1I 15=J1 15:=by rw [j1_sparse];decide +kernel
#print axioms j1_15
theorem cross15 (j:Fin 54):shortL 15 j.val=shortR 15 j.val:=by revert j;decide +kernel
#print axioms cross15
end D6Short565Checks
