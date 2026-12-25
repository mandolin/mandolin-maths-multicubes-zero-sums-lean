import D6Short552Coeff
namespace D6Short552Checks
open D6Short552Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_19:j0I 19=J0 19:=by rw [j0_sparse];decide +kernel
#print axioms j0_19
theorem j1_19:j1I 19=J1 19:=by rw [j1_sparse];decide +kernel
#print axioms j1_19
theorem cross19 (j:Fin 48):shortL 19 j.val=shortR 19 j.val:=by revert j;decide +kernel
#print axioms cross19
theorem j0_20:j0I 20=J0 20:=by rw [j0_sparse];decide +kernel
#print axioms j0_20
theorem j1_20:j1I 20=J1 20:=by rw [j1_sparse];decide +kernel
#print axioms j1_20
theorem cross20 (j:Fin 48):shortL 20 j.val=shortR 20 j.val:=by revert j;decide +kernel
#print axioms cross20
theorem j0_21:j0I 21=J0 21:=by rw [j0_sparse];decide +kernel
#print axioms j0_21
theorem j1_21:j1I 21=J1 21:=by rw [j1_sparse];decide +kernel
#print axioms j1_21
theorem cross21 (j:Fin 48):shortL 21 j.val=shortR 21 j.val:=by revert j;decide +kernel
#print axioms cross21
end D6Short552Checks

