import D6Direct567Source
namespace D6Direct567SourceRows
open D6Direct567Data D6Direct567Source D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source_row0 (j:Fin 36):rowAt 0 j.val=sourceRow 0 j.val:=by
 unfold rowAt
 rw [r0_exact]
 revert j;decide +kernel
#print axioms source_row0
theorem source_row1 (j:Fin 36):rowAt 1 j.val=sourceRow 1 j.val:=by
 unfold rowAt
 rw [r1_exact]
 revert j;decide +kernel
#print axioms source_row1
theorem source_row2 (j:Fin 36):rowAt 2 j.val=sourceRow 2 j.val:=by
 unfold rowAt
 rw [r2_exact]
 revert j;decide +kernel
#print axioms source_row2
end D6Direct567SourceRows
