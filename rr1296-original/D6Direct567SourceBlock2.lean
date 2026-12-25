import D6Direct567Source
namespace D6Direct567SourceRows
open D6Direct567Data D6Direct567Source D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source_row6 (j:Fin 36):rowAt 6 j.val=sourceRow 6 j.val:=by
 unfold rowAt
 rw [r6_exact]
 revert j;decide +kernel
#print axioms source_row6
theorem source_row7 (j:Fin 36):rowAt 7 j.val=sourceRow 7 j.val:=by
 unfold rowAt
 rw [r7_exact]
 revert j;decide +kernel
#print axioms source_row7
theorem source_row8 (j:Fin 36):rowAt 8 j.val=sourceRow 8 j.val:=by
 unfold rowAt
 rw [r8_exact]
 revert j;decide +kernel
#print axioms source_row8
end D6Direct567SourceRows
