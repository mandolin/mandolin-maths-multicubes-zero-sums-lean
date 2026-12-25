import D6Short563Coeff
namespace D6Short563Checks
open D6Short563Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_22:jI 22=J 22:=by rw [j_sparse];decide +kernel
#print axioms j_22
theorem cross22 (j:Fin 54):shortL 22 j.val=shortR 22 j.val:=by revert j;decide +kernel
#print axioms cross22
theorem j_23:jI 23=J 23:=by rw [j_sparse];decide +kernel
#print axioms j_23
theorem cross23 (j:Fin 54):shortL 23 j.val=shortR 23 j.val:=by revert j;decide +kernel
#print axioms cross23
end D6Short563Checks
