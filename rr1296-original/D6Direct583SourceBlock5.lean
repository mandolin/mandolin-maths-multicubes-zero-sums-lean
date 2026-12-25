import D6Direct583Source
namespace D6Direct583SourceRows
open D6Direct583Data D6Direct583Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source15 (j:Nat)(hj:j<45):rowAt 15 j=sourceRow 15 j:=by
 unfold rowAt
 rw [r15_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r14=_
 rw [←D6Direct582Data.r14_exact]
 change D6Direct582Data.rowAt 14 j=_
 rw [D6Direct582SourceAll.rowAt_source 14 j (by decide) hj]
 rfl
#print axioms source15
theorem source16 (j:Nat)(hj:j<45):rowAt 16 j=sourceRow 16 j:=by
 unfold rowAt
 rw [r16_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r15=_
 rw [←D6Direct582Data.r15_exact]
 change D6Direct582Data.rowAt 15 j=_
 rw [D6Direct582SourceAll.rowAt_source 15 j (by decide) hj]
 rfl
#print axioms source16
theorem source17 (j:Nat)(hj:j<45):rowAt 17 j=sourceRow 17 j:=by
 unfold rowAt
 rw [r17_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r16=_
 rw [←D6Direct582Data.r16_exact]
 change D6Direct582Data.rowAt 16 j=_
 rw [D6Direct582SourceAll.rowAt_source 16 j (by decide) hj]
 rfl
#print axioms source17
end D6Direct583SourceRows
