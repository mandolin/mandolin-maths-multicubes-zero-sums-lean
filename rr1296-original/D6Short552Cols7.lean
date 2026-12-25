import D6Short552Coeff
namespace D6Short552Checks
open D6Short552Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_7:j0I 7=J0 7:=by rw [j0_sparse];decide +kernel
#print axioms j0_7
theorem j1_7:j1I 7=J1 7:=by rw [j1_sparse];decide +kernel
#print axioms j1_7
theorem cross7 (j:Fin 48):shortL 7 j.val=shortR 7 j.val:=by revert j;decide +kernel
#print axioms cross7
theorem j0_8:j0I 8=J0 8:=by rw [j0_sparse];decide +kernel
#print axioms j0_8
theorem j1_8:j1I 8=J1 8:=by rw [j1_sparse];decide +kernel
#print axioms j1_8
theorem cross8 (j:Fin 48):shortL 8 j.val=shortR 8 j.val:=by revert j;decide +kernel
#print axioms cross8
theorem j0_9:j0I 9=J0 9:=by rw [j0_sparse];decide +kernel
#print axioms j0_9
theorem j1_9:j1I 9=J1 9:=by rw [j1_sparse];decide +kernel
#print axioms j1_9
theorem cross9 (j:Fin 48):shortL 9 j.val=shortR 9 j.val:=by revert j;decide +kernel
#print axioms cross9
end D6Short552Checks

