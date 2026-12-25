import D6Short545Coeff
namespace D6Short545Checks
open D6Short545Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j_0:jI 0=J 0:=by rw [j_sparse];decide +kernel
#print axioms j_0
theorem cross0 (j:Fin 45):shortL 0 j.val=shortR 0 j.val:=by revert j;decide +kernel
#print axioms cross0
end D6Short545Checks
