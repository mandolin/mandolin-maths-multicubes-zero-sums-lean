import D6Direct567Source
namespace D6Direct567SourceRows
open D6Direct567Data D6Direct567Source D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source_row3 (j:Fin 36):rowAt 3 j.val=sourceRow 3 j.val:=by
 unfold rowAt
 rw [r3_exact]
 revert j;decide +kernel
#print axioms source_row3
theorem source_row4 (j:Fin 36):rowAt 4 j.val=sourceRow 4 j.val:=by
 unfold rowAt
 rw [r4_exact]
 revert j;decide +kernel
#print axioms source_row4
theorem source_row5 (j:Fin 36):rowAt 5 j.val=sourceRow 5 j.val:=by
 unfold rowAt
 rw [r5_exact]
 revert j;decide +kernel
#print axioms source_row5
end D6Direct567SourceRows
