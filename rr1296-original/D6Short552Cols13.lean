import D6Short552Coeff
namespace D6Short552Checks
open D6Short552Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_13:j0I 13=J0 13:=by rw [j0_sparse];decide +kernel
#print axioms j0_13
theorem j1_13:j1I 13=J1 13:=by rw [j1_sparse];decide +kernel
#print axioms j1_13
theorem cross13 (j:Fin 48):shortL 13 j.val=shortR 13 j.val:=by revert j;decide +kernel
#print axioms cross13
theorem j0_14:j0I 14=J0 14:=by rw [j0_sparse];decide +kernel
#print axioms j0_14
theorem j1_14:j1I 14=J1 14:=by rw [j1_sparse];decide +kernel
#print axioms j1_14
theorem cross14 (j:Fin 48):shortL 14 j.val=shortR 14 j.val:=by revert j;decide +kernel
#print axioms cross14
theorem j0_15:j0I 15=J0 15:=by rw [j0_sparse];decide +kernel
#print axioms j0_15
theorem j1_15:j1I 15=J1 15:=by rw [j1_sparse];decide +kernel
#print axioms j1_15
theorem cross15 (j:Fin 48):shortL 15 j.val=shortR 15 j.val:=by revert j;decide +kernel
#print axioms cross15
end D6Short552Checks

