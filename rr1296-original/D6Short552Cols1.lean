import D6Short552Coeff
namespace D6Short552Checks
open D6Short552Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_1:j0I 1=J0 1:=by rw [j0_sparse];decide +kernel
#print axioms j0_1
theorem j1_1:j1I 1=J1 1:=by rw [j1_sparse];decide +kernel
#print axioms j1_1
theorem cross1 (j:Fin 48):shortL 1 j.val=shortR 1 j.val:=by revert j;decide +kernel
#print axioms cross1
theorem j0_2:j0I 2=J0 2:=by rw [j0_sparse];decide +kernel
#print axioms j0_2
theorem j1_2:j1I 2=J1 2:=by rw [j1_sparse];decide +kernel
#print axioms j1_2
theorem cross2 (j:Fin 48):shortL 2 j.val=shortR 2 j.val:=by revert j;decide +kernel
#print axioms cross2
theorem j0_3:j0I 3=J0 3:=by rw [j0_sparse];decide +kernel
#print axioms j0_3
theorem j1_3:j1I 3=J1 3:=by rw [j1_sparse];decide +kernel
#print axioms j1_3
theorem cross3 (j:Fin 48):shortL 3 j.val=shortR 3 j.val:=by revert j;decide +kernel
#print axioms cross3
end D6Short552Checks

