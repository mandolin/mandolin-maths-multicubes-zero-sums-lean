import D6Short554Coeff
namespace D6Short554Checks
open D6Short554Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_7:j0I 7=J0 7:=by rw [j0_sparse];decide +kernel
#print axioms j0_7
theorem j1_7:j1I 7=J1 7:=by rw [j1_sparse];decide +kernel
#print axioms j1_7
theorem j2_7:j2I 7=J2 7:=by rw [j2_sparse];decide +kernel
#print axioms j2_7
theorem j3_7:j3I 7=J3 7:=by rw [j3_sparse];decide +kernel
#print axioms j3_7
theorem cross7 (j:Fin 51):shortL 7 j.val=shortR 7 j.val:=by revert j;decide +kernel
#print axioms cross7
theorem j0_8:j0I 8=J0 8:=by rw [j0_sparse];decide +kernel
#print axioms j0_8
theorem j1_8:j1I 8=J1 8:=by rw [j1_sparse];decide +kernel
#print axioms j1_8
theorem j2_8:j2I 8=J2 8:=by rw [j2_sparse];decide +kernel
#print axioms j2_8
theorem j3_8:j3I 8=J3 8:=by rw [j3_sparse];decide +kernel
#print axioms j3_8
theorem cross8 (j:Fin 51):shortL 8 j.val=shortR 8 j.val:=by revert j;decide +kernel
#print axioms cross8
end D6Short554Checks
