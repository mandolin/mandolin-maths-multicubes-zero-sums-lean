import D6Short554Coeff
namespace D6Short554Checks
open D6Short554Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_11:j0I 11=J0 11:=by rw [j0_sparse];decide +kernel
#print axioms j0_11
theorem j1_11:j1I 11=J1 11:=by rw [j1_sparse];decide +kernel
#print axioms j1_11
theorem j2_11:j2I 11=J2 11:=by rw [j2_sparse];decide +kernel
#print axioms j2_11
theorem j3_11:j3I 11=J3 11:=by rw [j3_sparse];decide +kernel
#print axioms j3_11
theorem cross11 (j:Fin 51):shortL 11 j.val=shortR 11 j.val:=by revert j;decide +kernel
#print axioms cross11
theorem j0_12:j0I 12=J0 12:=by rw [j0_sparse];decide +kernel
#print axioms j0_12
theorem j1_12:j1I 12=J1 12:=by rw [j1_sparse];decide +kernel
#print axioms j1_12
theorem j2_12:j2I 12=J2 12:=by rw [j2_sparse];decide +kernel
#print axioms j2_12
theorem j3_12:j3I 12=J3 12:=by rw [j3_sparse];decide +kernel
#print axioms j3_12
theorem cross12 (j:Fin 51):shortL 12 j.val=shortR 12 j.val:=by revert j;decide +kernel
#print axioms cross12
end D6Short554Checks
