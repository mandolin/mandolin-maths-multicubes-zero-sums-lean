import D6Short548Coeff
namespace D6Short548Checks
open D6Short548Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_7:jI 7=J 7:=by rw [j_sparse];decide +kernel
#print axioms j_7
theorem cross7 (j:Fin 48):shortL 7 j.val=shortR 7 j.val:=by revert j;decide +kernel
#print axioms cross7
theorem j_8:jI 8=J 8:=by rw [j_sparse];decide +kernel
#print axioms j_8
theorem cross8 (j:Fin 48):shortL 8 j.val=shortR 8 j.val:=by revert j;decide +kernel
#print axioms cross8
theorem j_9:jI 9=J 9:=by rw [j_sparse];decide +kernel
#print axioms j_9
theorem cross9 (j:Fin 48):shortL 9 j.val=shortR 9 j.val:=by revert j;decide +kernel
#print axioms cross9
end D6Short548Checks
