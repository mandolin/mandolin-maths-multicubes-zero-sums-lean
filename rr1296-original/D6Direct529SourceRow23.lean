import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source23_finite (j:Fin 48):rowAt 23 j.val=sourceRow 23 j.val:=by
 unfold rowAt
 rw [r23_exact]
 revert j;decide +kernel
theorem source23 (j:Nat)(hj:j<48):rowAt 23 j=sourceRow 23 j:=source23_finite ⟨j,hj⟩
#print axioms source23_finite
#print axioms source23
end D6Direct529SourceProofs