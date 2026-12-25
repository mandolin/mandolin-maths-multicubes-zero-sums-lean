import D6Short544Coeff
namespace D6Short544Checks
open D6Short544Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_4:jI 4=J 4:=by rw [j_sparse];decide +kernel
#print axioms j_4
theorem cross4 (j:Fin 45):shortL 4 j.val=shortR 4 j.val:=by revert j;decide +kernel
#print axioms cross4
theorem j_5:jI 5=J 5:=by rw [j_sparse];decide +kernel
#print axioms j_5
theorem cross5 (j:Fin 45):shortL 5 j.val=shortR 5 j.val:=by revert j;decide +kernel
#print axioms cross5
theorem j_6:jI 6=J 6:=by rw [j_sparse];decide +kernel
#print axioms j_6
theorem cross6 (j:Fin 45):shortL 6 j.val=shortR 6 j.val:=by revert j;decide +kernel
#print axioms cross6
end D6Short544Checks
