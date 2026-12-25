import D6Short552Coeff
namespace D6Short552Checks
open D6Short552Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_22:j0I 22=J0 22:=by rw [j0_sparse];decide +kernel
#print axioms j0_22
theorem j1_22:j1I 22=J1 22:=by rw [j1_sparse];decide +kernel
#print axioms j1_22
theorem cross22 (j:Fin 48):shortL 22 j.val=shortR 22 j.val:=by revert j;decide +kernel
#print axioms cross22
theorem j0_23:j0I 23=J0 23:=by rw [j0_sparse];decide +kernel
#print axioms j0_23
theorem j1_23:j1I 23=J1 23:=by rw [j1_sparse];decide +kernel
#print axioms j1_23
theorem cross23 (j:Fin 48):shortL 23 j.val=shortR 23 j.val:=by revert j;decide +kernel
#print axioms cross23
end D6Short552Checks

