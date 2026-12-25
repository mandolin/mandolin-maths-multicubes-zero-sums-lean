import D6Short547Coeff
namespace D6Short547Checks
open D6Short547Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_3:j0I 3=J0 3:=by rw [j0_sparse];decide +kernel
#print axioms j0_3
theorem j1_3:j1I 3=J1 3:=by rw [j1_sparse];decide +kernel
#print axioms j1_3
theorem j2_3:j2I 3=J2 3:=by rw [j2_sparse];decide +kernel
#print axioms j2_3
theorem j3_3:j3I 3=J3 3:=by rw [j3_sparse];decide +kernel
#print axioms j3_3
theorem cross3 (j:Fin 48):shortL 3 j.val=shortR 3 j.val:=by revert j;decide +kernel
#print axioms cross3
theorem j0_4:j0I 4=J0 4:=by rw [j0_sparse];decide +kernel
#print axioms j0_4
theorem j1_4:j1I 4=J1 4:=by rw [j1_sparse];decide +kernel
#print axioms j1_4
theorem j2_4:j2I 4=J2 4:=by rw [j2_sparse];decide +kernel
#print axioms j2_4
theorem j3_4:j3I 4=J3 4:=by rw [j3_sparse];decide +kernel
#print axioms j3_4
theorem cross4 (j:Fin 48):shortL 4 j.val=shortR 4 j.val:=by revert j;decide +kernel
#print axioms cross4
end D6Short547Checks
