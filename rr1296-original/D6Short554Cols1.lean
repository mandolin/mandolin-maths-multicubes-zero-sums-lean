import D6Short554Coeff
namespace D6Short554Checks
open D6Short554Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_1:j0I 1=J0 1:=by rw [j0_sparse];decide +kernel
#print axioms j0_1
theorem j1_1:j1I 1=J1 1:=by rw [j1_sparse];decide +kernel
#print axioms j1_1
theorem j2_1:j2I 1=J2 1:=by rw [j2_sparse];decide +kernel
#print axioms j2_1
theorem j3_1:j3I 1=J3 1:=by rw [j3_sparse];decide +kernel
#print axioms j3_1
theorem cross1 (j:Fin 51):shortL 1 j.val=shortR 1 j.val:=by revert j;decide +kernel
#print axioms cross1
theorem j0_2:j0I 2=J0 2:=by rw [j0_sparse];decide +kernel
#print axioms j0_2
theorem j1_2:j1I 2=J1 2:=by rw [j1_sparse];decide +kernel
#print axioms j1_2
theorem j2_2:j2I 2=J2 2:=by rw [j2_sparse];decide +kernel
#print axioms j2_2
theorem j3_2:j3I 2=J3 2:=by rw [j3_sparse];decide +kernel
#print axioms j3_2
theorem cross2 (j:Fin 51):shortL 2 j.val=shortR 2 j.val:=by revert j;decide +kernel
#print axioms cross2
end D6Short554Checks
