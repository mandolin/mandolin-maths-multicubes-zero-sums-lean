import D6Short547Coeff
namespace D6Short547Checks
open D6Short547Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_19:j0I 19=J0 19:=by rw [j0_sparse];decide +kernel
#print axioms j0_19
theorem j1_19:j1I 19=J1 19:=by rw [j1_sparse];decide +kernel
#print axioms j1_19
theorem j2_19:j2I 19=J2 19:=by rw [j2_sparse];decide +kernel
#print axioms j2_19
theorem j3_19:j3I 19=J3 19:=by rw [j3_sparse];decide +kernel
#print axioms j3_19
theorem cross19 (j:Fin 48):shortL 19 j.val=shortR 19 j.val:=by revert j;decide +kernel
#print axioms cross19
theorem j0_20:j0I 20=J0 20:=by rw [j0_sparse];decide +kernel
#print axioms j0_20
theorem j1_20:j1I 20=J1 20:=by rw [j1_sparse];decide +kernel
#print axioms j1_20
theorem j2_20:j2I 20=J2 20:=by rw [j2_sparse];decide +kernel
#print axioms j2_20
theorem j3_20:j3I 20=J3 20:=by rw [j3_sparse];decide +kernel
#print axioms j3_20
theorem cross20 (j:Fin 48):shortL 20 j.val=shortR 20 j.val:=by revert j;decide +kernel
#print axioms cross20
end D6Short547Checks
