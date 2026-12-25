import D6Direct583Source
namespace D6Direct583SourceRows
open D6Direct583Data D6Direct583Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source3 (j:Nat)(hj:j<45):rowAt 3 j=sourceRow 3 j:=by
 unfold rowAt
 rw [r3_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r3=_
 rw [←D6Direct582Data.r3_exact]
 change D6Direct582Data.rowAt 3 j=_
 rw [D6Direct582SourceAll.rowAt_source 3 j (by decide) hj]
 rfl
#print axioms source3
theorem source4 (j:Nat)(hj:j<45):rowAt 4 j=sourceRow 4 j:=by
 unfold rowAt
 rw [r4_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r4=_
 rw [←D6Direct582Data.r4_exact]
 change D6Direct582Data.rowAt 4 j=_
 rw [D6Direct582SourceAll.rowAt_source 4 j (by decide) hj]
 rfl
#print axioms source4
theorem source5 (j:Nat)(hj:j<45):rowAt 5 j=sourceRow 5 j:=by
 unfold rowAt
 rw [r5_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r5=_
 rw [←D6Direct582Data.r5_exact]
 change D6Direct582Data.rowAt 5 j=_
 rw [D6Direct582SourceAll.rowAt_source 5 j (by decide) hj]
 rfl
#print axioms source5
end D6Direct583SourceRows
