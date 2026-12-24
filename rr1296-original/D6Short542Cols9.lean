import D6Short542Coeff
namespace D6Short542Checks
open D6Short542Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_9:j0I 9=J0 9:=by rw [j0_sparse];decide +kernel
#print axioms j0_9
theorem j1_9:j1I 9=J1 9:=by rw [j1_sparse];decide +kernel
#print axioms j1_9
theorem j2_9:j2I 9=J2 9:=by rw [j2_sparse];decide +kernel
#print axioms j2_9
theorem j3_9:j3I 9=J3 9:=by rw [j3_sparse];decide +kernel
#print axioms j3_9
theorem cross9 (j:Fin 45):shortL 9 j.val=shortR 9 j.val:=by revert j;decide +kernel
#print axioms cross9
theorem j0_10:j0I 10=J0 10:=by rw [j0_sparse];decide +kernel
#print axioms j0_10
theorem j1_10:j1I 10=J1 10:=by rw [j1_sparse];decide +kernel
#print axioms j1_10
theorem j2_10:j2I 10=J2 10:=by rw [j2_sparse];decide +kernel
#print axioms j2_10
theorem j3_10:j3I 10=J3 10:=by rw [j3_sparse];decide +kernel
#print axioms j3_10
theorem cross10 (j:Fin 45):shortL 10 j.val=shortR 10 j.val:=by revert j;decide +kernel
#print axioms cross10
end D6Short542Checks
