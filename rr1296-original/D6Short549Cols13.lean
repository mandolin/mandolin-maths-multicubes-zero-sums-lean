import D6Short549Coeff
namespace D6Short549Checks
open D6Short549Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_13:j0I 13=J0 13:=by rw [j0_sparse];decide +kernel
#print axioms j0_13
theorem j1_13:j1I 13=J1 13:=by rw [j1_sparse];decide +kernel
#print axioms j1_13
theorem j2_13:j2I 13=J2 13:=by rw [j2_sparse];decide +kernel
#print axioms j2_13
theorem j3_13:j3I 13=J3 13:=by rw [j3_sparse];decide +kernel
#print axioms j3_13
theorem cross13 (j:Fin 45):shortL 13 j.val=shortR 13 j.val:=by revert j;decide +kernel
#print axioms cross13
theorem j0_14:j0I 14=J0 14:=by rw [j0_sparse];decide +kernel
#print axioms j0_14
theorem j1_14:j1I 14=J1 14:=by rw [j1_sparse];decide +kernel
#print axioms j1_14
theorem j2_14:j2I 14=J2 14:=by rw [j2_sparse];decide +kernel
#print axioms j2_14
theorem j3_14:j3I 14=J3 14:=by rw [j3_sparse];decide +kernel
#print axioms j3_14
theorem cross14 (j:Fin 45):shortL 14 j.val=shortR 14 j.val:=by revert j;decide +kernel
#print axioms cross14
end D6Short549Checks
