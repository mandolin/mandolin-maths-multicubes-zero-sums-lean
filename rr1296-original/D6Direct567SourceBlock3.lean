import D6Direct567Source
namespace D6Direct567SourceRows
open D6Direct567Data D6Direct567Source D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source_row9 (j:Fin 36):rowAt 9 j.val=sourceRow 9 j.val:=by
 unfold rowAt
 rw [r9_exact]
 revert j;decide +kernel
#print axioms source_row9
theorem source_row10 (j:Fin 36):rowAt 10 j.val=sourceRow 10 j.val:=by
 unfold rowAt
 rw [r10_exact]
 revert j;decide +kernel
#print axioms source_row10
theorem source_row11 (j:Fin 36):rowAt 11 j.val=sourceRow 11 j.val:=by
 unfold rowAt
 rw [r11_exact]
 revert j;decide +kernel
#print axioms source_row11
end D6Direct567SourceRows
