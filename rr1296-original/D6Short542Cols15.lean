import D6Short542Coeff
namespace D6Short542Checks
open D6Short542Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_15:j0I 15=J0 15:=by rw [j0_sparse];decide +kernel
#print axioms j0_15
theorem j1_15:j1I 15=J1 15:=by rw [j1_sparse];decide +kernel
#print axioms j1_15
theorem j2_15:j2I 15=J2 15:=by rw [j2_sparse];decide +kernel
#print axioms j2_15
theorem j3_15:j3I 15=J3 15:=by rw [j3_sparse];decide +kernel
#print axioms j3_15
theorem cross15 (j:Fin 45):shortL 15 j.val=shortR 15 j.val:=by revert j;decide +kernel
#print axioms cross15
theorem j0_16:j0I 16=J0 16:=by rw [j0_sparse];decide +kernel
#print axioms j0_16
theorem j1_16:j1I 16=J1 16:=by rw [j1_sparse];decide +kernel
#print axioms j1_16
theorem j2_16:j2I 16=J2 16:=by rw [j2_sparse];decide +kernel
#print axioms j2_16
theorem j3_16:j3I 16=J3 16:=by rw [j3_sparse];decide +kernel
#print axioms j3_16
theorem cross16 (j:Fin 45):shortL 16 j.val=shortR 16 j.val:=by revert j;decide +kernel
#print axioms cross16
end D6Short542Checks
