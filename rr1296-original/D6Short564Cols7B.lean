import D6Short564Coeff
namespace D6Short564Checks
open D6Short564Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_9:j0I 9=J0 9:=by rw [j0_sparse];decide +kernel
#print axioms j0_9
theorem j1_9:j1I 9=J1 9:=by rw [j1_sparse];decide +kernel
#print axioms j1_9
theorem cross9 (j:Fin 54):shortL 9 j.val=shortR 9 j.val:=by revert j;decide +kernel
#print axioms cross9
end D6Short564Checks
