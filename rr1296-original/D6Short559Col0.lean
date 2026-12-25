import D6Short559Coeff
namespace D6Short559Checks
open D6Short559Coeff D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem j0_0:j0I 0=J0 0:=by rw [j0_sparse];decide +kernel
#print axioms j0_0
theorem j1_0:j1I 0=J1 0:=by rw [j1_sparse];decide +kernel
#print axioms j1_0
theorem j2_0:j2I 0=J2 0:=by rw [j2_sparse];decide +kernel
#print axioms j2_0
theorem j3_0:j3I 0=J3 0:=by rw [j3_sparse];decide +kernel
#print axioms j3_0
theorem cross0 (j:Fin 51):shortL 0 j.val=shortR 0 j.val:=by revert j;decide +kernel
#print axioms cross0
end D6Short559Checks
