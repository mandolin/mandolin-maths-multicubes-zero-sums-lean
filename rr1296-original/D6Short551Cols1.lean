import D6Short551Coeff
namespace D6Short551Checks
open D6Short551Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_1:jI 1=J 1:=by rw [j_sparse];decide +kernel
#print axioms j_1
theorem cross1 (j:Fin 48):shortL 1 j.val=shortR 1 j.val:=by revert j;decide +kernel
#print axioms cross1
theorem j_2:jI 2=J 2:=by rw [j_sparse];decide +kernel
#print axioms j_2
theorem cross2 (j:Fin 48):shortL 2 j.val=shortR 2 j.val:=by revert j;decide +kernel
#print axioms cross2
theorem j_3:jI 3=J 3:=by rw [j_sparse];decide +kernel
#print axioms j_3
theorem cross3 (j:Fin 48):shortL 3 j.val=shortR 3 j.val:=by revert j;decide +kernel
#print axioms cross3
end D6Short551Checks
