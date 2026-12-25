import D6Direct581Source
namespace D6Direct581SourceRows
open D6Direct581Data D6Direct581Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source9 (j:Nat)(hj:j<45):rowAt 9 j=sourceRow 9 j:=by
 unfold rowAt
 rw [r9_exact]
 change D6Direct522Data.lookup j D6Direct580Data.r9=_
 rw [←D6Direct580Data.r9_exact]
 change D6Direct580Data.rowAt 9 j=_
 rw [D6Direct580SourceAll.rowAt_source 9 j (by decide) hj]
 rfl
#print axioms source9
theorem source10 (j:Nat)(hj:j<45):rowAt 10 j=sourceRow 10 j:=by
 unfold rowAt
 rw [r10_exact]
 change D6Direct522Data.lookup j D6Direct580Data.r10=_
 rw [←D6Direct580Data.r10_exact]
 change D6Direct580Data.rowAt 10 j=_
 rw [D6Direct580SourceAll.rowAt_source 10 j (by decide) hj]
 rfl
#print axioms source10
theorem source11 (j:Nat)(hj:j<45):rowAt 11 j=sourceRow 11 j:=by
 unfold rowAt
 rw [r11_exact]
 change D6Direct522Data.lookup j D6Direct580Data.r11=_
 rw [←D6Direct580Data.r11_exact]
 change D6Direct580Data.rowAt 11 j=_
 rw [D6Direct580SourceAll.rowAt_source 11 j (by decide) hj]
 rfl
#print axioms source11
end D6Direct581SourceRows
