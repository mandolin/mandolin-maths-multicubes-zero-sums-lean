import D6Short552Coeff
namespace D6Short552Checks
open D6Short552Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_4:j0I 4=J0 4:=by rw [j0_sparse];decide +kernel
#print axioms j0_4
theorem j1_4:j1I 4=J1 4:=by rw [j1_sparse];decide +kernel
#print axioms j1_4
theorem cross4 (j:Fin 48):shortL 4 j.val=shortR 4 j.val:=by revert j;decide +kernel
#print axioms cross4
theorem j0_5:j0I 5=J0 5:=by rw [j0_sparse];decide +kernel
#print axioms j0_5
theorem j1_5:j1I 5=J1 5:=by rw [j1_sparse];decide +kernel
#print axioms j1_5
theorem cross5 (j:Fin 48):shortL 5 j.val=shortR 5 j.val:=by revert j;decide +kernel
#print axioms cross5
theorem j0_6:j0I 6=J0 6:=by rw [j0_sparse];decide +kernel
#print axioms j0_6
theorem j1_6:j1I 6=J1 6:=by rw [j1_sparse];decide +kernel
#print axioms j1_6
theorem cross6 (j:Fin 48):shortL 6 j.val=shortR 6 j.val:=by revert j;decide +kernel
#print axioms cross6
end D6Short552Checks

