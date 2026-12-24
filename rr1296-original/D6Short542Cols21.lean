import D6Short542Coeff
namespace D6Short542Checks
open D6Short542Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_21:j0I 21=J0 21:=by rw [j0_sparse];decide +kernel
#print axioms j0_21
theorem j1_21:j1I 21=J1 21:=by rw [j1_sparse];decide +kernel
#print axioms j1_21
theorem j2_21:j2I 21=J2 21:=by rw [j2_sparse];decide +kernel
#print axioms j2_21
theorem j3_21:j3I 21=J3 21:=by rw [j3_sparse];decide +kernel
#print axioms j3_21
theorem cross21 (j:Fin 45):shortL 21 j.val=shortR 21 j.val:=by revert j;decide +kernel
#print axioms cross21
theorem j0_22:j0I 22=J0 22:=by rw [j0_sparse];decide +kernel
#print axioms j0_22
theorem j1_22:j1I 22=J1 22:=by rw [j1_sparse];decide +kernel
#print axioms j1_22
theorem j2_22:j2I 22=J2 22:=by rw [j2_sparse];decide +kernel
#print axioms j2_22
theorem j3_22:j3I 22=J3 22:=by rw [j3_sparse];decide +kernel
#print axioms j3_22
theorem cross22 (j:Fin 45):shortL 22 j.val=shortR 22 j.val:=by revert j;decide +kernel
#print axioms cross22
end D6Short542Checks
