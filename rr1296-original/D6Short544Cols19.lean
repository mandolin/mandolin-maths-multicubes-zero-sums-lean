import D6Short544Coeff
namespace D6Short544Checks
open D6Short544Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_19:jI 19=J 19:=by rw [j_sparse];decide +kernel
#print axioms j_19
theorem cross19 (j:Fin 45):shortL 19 j.val=shortR 19 j.val:=by revert j;decide +kernel
#print axioms cross19
theorem j_20:jI 20=J 20:=by rw [j_sparse];decide +kernel
#print axioms j_20
theorem cross20 (j:Fin 45):shortL 20 j.val=shortR 20 j.val:=by revert j;decide +kernel
#print axioms cross20
theorem j_21:jI 21=J 21:=by rw [j_sparse];decide +kernel
#print axioms j_21
theorem cross21 (j:Fin 45):shortL 21 j.val=shortR 21 j.val:=by revert j;decide +kernel
#print axioms cross21
end D6Short544Checks
