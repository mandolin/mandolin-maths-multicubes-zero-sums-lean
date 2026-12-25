import D6Short565Coeff
namespace D6Short565Checks
open D6Short565Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_18:j0I 18=J0 18:=by rw [j0_sparse];decide +kernel
#print axioms j0_18
theorem j1_18:j1I 18=J1 18:=by rw [j1_sparse];decide +kernel
#print axioms j1_18
theorem cross18 (j:Fin 54):shortL 18 j.val=shortR 18 j.val:=by revert j;decide +kernel
#print axioms cross18
end D6Short565Checks
