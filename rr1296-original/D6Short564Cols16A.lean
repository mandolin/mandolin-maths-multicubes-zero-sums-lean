import D6Short564Coeff
namespace D6Short564Checks
open D6Short564Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_16:j0I 16=J0 16:=by rw [j0_sparse];decide +kernel
#print axioms j0_16
theorem j1_16:j1I 16=J1 16:=by rw [j1_sparse];decide +kernel
#print axioms j1_16
theorem cross16 (j:Fin 54):shortL 16 j.val=shortR 16 j.val:=by revert j;decide +kernel
#print axioms cross16
theorem j0_17:j0I 17=J0 17:=by rw [j0_sparse];decide +kernel
#print axioms j0_17
theorem j1_17:j1I 17=J1 17:=by rw [j1_sparse];decide +kernel
#print axioms j1_17
theorem cross17 (j:Fin 54):shortL 17 j.val=shortR 17 j.val:=by revert j;decide +kernel
#print axioms cross17
end D6Short564Checks
