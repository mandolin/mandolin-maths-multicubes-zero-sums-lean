import D6Short544Coeff
namespace D6Short544Checks
open D6Short544Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_10:jI 10=J 10:=by rw [j_sparse];decide +kernel
#print axioms j_10
theorem cross10 (j:Fin 45):shortL 10 j.val=shortR 10 j.val:=by revert j;decide +kernel
#print axioms cross10
theorem j_11:jI 11=J 11:=by rw [j_sparse];decide +kernel
#print axioms j_11
theorem cross11 (j:Fin 45):shortL 11 j.val=shortR 11 j.val:=by revert j;decide +kernel
#print axioms cross11
theorem j_12:jI 12=J 12:=by rw [j_sparse];decide +kernel
#print axioms j_12
theorem cross12 (j:Fin 45):shortL 12 j.val=shortR 12 j.val:=by revert j;decide +kernel
#print axioms cross12
end D6Short544Checks
