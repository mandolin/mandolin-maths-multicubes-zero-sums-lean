import D6Short552Coeff
namespace D6Short552Checks
open D6Short552Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_10:j0I 10=J0 10:=by rw [j0_sparse];decide +kernel
#print axioms j0_10
theorem j1_10:j1I 10=J1 10:=by rw [j1_sparse];decide +kernel
#print axioms j1_10
theorem cross10 (j:Fin 48):shortL 10 j.val=shortR 10 j.val:=by revert j;decide +kernel
#print axioms cross10
theorem j0_11:j0I 11=J0 11:=by rw [j0_sparse];decide +kernel
#print axioms j0_11
theorem j1_11:j1I 11=J1 11:=by rw [j1_sparse];decide +kernel
#print axioms j1_11
theorem cross11 (j:Fin 48):shortL 11 j.val=shortR 11 j.val:=by revert j;decide +kernel
#print axioms cross11
theorem j0_12:j0I 12=J0 12:=by rw [j0_sparse];decide +kernel
#print axioms j0_12
theorem j1_12:j1I 12=J1 12:=by rw [j1_sparse];decide +kernel
#print axioms j1_12
theorem cross12 (j:Fin 48):shortL 12 j.val=shortR 12 j.val:=by revert j;decide +kernel
#print axioms cross12
end D6Short552Checks

