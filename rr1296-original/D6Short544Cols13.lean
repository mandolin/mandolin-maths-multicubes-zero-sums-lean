import D6Short544Coeff
namespace D6Short544Checks
open D6Short544Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_13:jI 13=J 13:=by rw [j_sparse];decide +kernel
#print axioms j_13
theorem cross13 (j:Fin 45):shortL 13 j.val=shortR 13 j.val:=by revert j;decide +kernel
#print axioms cross13
theorem j_14:jI 14=J 14:=by rw [j_sparse];decide +kernel
#print axioms j_14
theorem cross14 (j:Fin 45):shortL 14 j.val=shortR 14 j.val:=by revert j;decide +kernel
#print axioms cross14
theorem j_15:jI 15=J 15:=by rw [j_sparse];decide +kernel
#print axioms j_15
theorem cross15 (j:Fin 45):shortL 15 j.val=shortR 15 j.val:=by revert j;decide +kernel
#print axioms cross15
end D6Short544Checks
