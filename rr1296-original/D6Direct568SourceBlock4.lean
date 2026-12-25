import D6Direct529SourceReuseCore
import D6Direct568Source
namespace D6Direct568SourceRows
open D6Direct568Data D6Direct568Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem literal12 (j:Fin 39):rowAt 12 j.val=sourceRow 12 j.val:=by
 unfold rowAt
 rw [r12_exact]
 revert j;decide +kernel
theorem source12 (j:Nat)(hj:j<39):rowAt 12 j=sourceRow 12 j:=literal12 ⟨j,hj⟩
#print axioms literal12
#print axioms source12
theorem literal13 (j:Fin 39):rowAt 13 j.val=sourceRow 13 j.val:=by
 unfold rowAt
 rw [r13_exact]
 revert j;decide +kernel
theorem source13 (j:Nat)(hj:j<39):rowAt 13 j=sourceRow 13 j:=literal13 ⟨j,hj⟩
#print axioms literal13
#print axioms source13
theorem literal14 (j:Fin 39):rowAt 14 j.val=sourceRow 14 j.val:=by
 unfold rowAt
 rw [r14_exact]
 revert j;decide +kernel
theorem source14 (j:Nat)(hj:j<39):rowAt 14 j=sourceRow 14 j:=literal14 ⟨j,hj⟩
#print axioms literal14
#print axioms source14
end D6Direct568SourceRows
