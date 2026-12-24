import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source9_finite (j:Fin 48):rowAt 9 j.val=sourceRow 9 j.val:=by
 unfold rowAt
 rw [r9_exact]
 revert j;decide +kernel
theorem source9 (j:Nat)(hj:j<48):rowAt 9 j=sourceRow 9 j:=source9_finite ⟨j,hj⟩
#print axioms source9_finite
#print axioms source9
end D6Direct529SourceProofs