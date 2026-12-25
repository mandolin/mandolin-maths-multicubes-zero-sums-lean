import D6Short547Coeff
namespace D6Short547Checks
open D6Short547Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_17:j0I 17=J0 17:=by rw [j0_sparse];decide +kernel
#print axioms j0_17
theorem j1_17:j1I 17=J1 17:=by rw [j1_sparse];decide +kernel
#print axioms j1_17
theorem j2_17:j2I 17=J2 17:=by rw [j2_sparse];decide +kernel
#print axioms j2_17
theorem j3_17:j3I 17=J3 17:=by rw [j3_sparse];decide +kernel
#print axioms j3_17
theorem cross17 (j:Fin 48):shortL 17 j.val=shortR 17 j.val:=by revert j;decide +kernel
#print axioms cross17
theorem j0_18:j0I 18=J0 18:=by rw [j0_sparse];decide +kernel
#print axioms j0_18
theorem j1_18:j1I 18=J1 18:=by rw [j1_sparse];decide +kernel
#print axioms j1_18
theorem j2_18:j2I 18=J2 18:=by rw [j2_sparse];decide +kernel
#print axioms j2_18
theorem j3_18:j3I 18=J3 18:=by rw [j3_sparse];decide +kernel
#print axioms j3_18
theorem cross18 (j:Fin 48):shortL 18 j.val=shortR 18 j.val:=by revert j;decide +kernel
#print axioms cross18
end D6Short547Checks
