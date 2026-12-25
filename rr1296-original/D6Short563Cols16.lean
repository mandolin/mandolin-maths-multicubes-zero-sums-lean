import D6Short563Coeff
namespace D6Short563Checks
open D6Short563Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_16:jI 16=J 16:=by rw [j_sparse];decide +kernel
#print axioms j_16
theorem cross16 (j:Fin 54):shortL 16 j.val=shortR 16 j.val:=by revert j;decide +kernel
#print axioms cross16
theorem j_17:jI 17=J 17:=by rw [j_sparse];decide +kernel
#print axioms j_17
theorem cross17 (j:Fin 54):shortL 17 j.val=shortR 17 j.val:=by revert j;decide +kernel
#print axioms cross17
theorem j_18:jI 18=J 18:=by rw [j_sparse];decide +kernel
#print axioms j_18
theorem cross18 (j:Fin 54):shortL 18 j.val=shortR 18 j.val:=by revert j;decide +kernel
#print axioms cross18
end D6Short563Checks
