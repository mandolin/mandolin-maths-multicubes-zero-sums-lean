import D6Short554Coeff
namespace D6Short554Checks
open D6Short554Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_5:j0I 5=J0 5:=by rw [j0_sparse];decide +kernel
#print axioms j0_5
theorem j1_5:j1I 5=J1 5:=by rw [j1_sparse];decide +kernel
#print axioms j1_5
theorem j2_5:j2I 5=J2 5:=by rw [j2_sparse];decide +kernel
#print axioms j2_5
theorem j3_5:j3I 5=J3 5:=by rw [j3_sparse];decide +kernel
#print axioms j3_5
theorem cross5 (j:Fin 51):shortL 5 j.val=shortR 5 j.val:=by revert j;decide +kernel
#print axioms cross5
theorem j0_6:j0I 6=J0 6:=by rw [j0_sparse];decide +kernel
#print axioms j0_6
theorem j1_6:j1I 6=J1 6:=by rw [j1_sparse];decide +kernel
#print axioms j1_6
theorem j2_6:j2I 6=J2 6:=by rw [j2_sparse];decide +kernel
#print axioms j2_6
theorem j3_6:j3I 6=J3 6:=by rw [j3_sparse];decide +kernel
#print axioms j3_6
theorem cross6 (j:Fin 51):shortL 6 j.val=shortR 6 j.val:=by revert j;decide +kernel
#print axioms cross6
end D6Short554Checks
