import D6Direct583Source
namespace D6Direct583SourceRows
open D6Direct583Data D6Direct583Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source6 (j:Nat)(hj:j<45):rowAt 6 j=sourceRow 6 j:=by
 unfold rowAt
 rw [r6_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r6=_
 rw [←D6Direct582Data.r6_exact]
 change D6Direct582Data.rowAt 6 j=_
 rw [D6Direct582SourceAll.rowAt_source 6 j (by decide) hj]
 rfl
#print axioms source6
theorem source7 (j:Nat)(hj:j<45):rowAt 7 j=sourceRow 7 j:=by
 unfold rowAt
 rw [r7_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r7=_
 rw [←D6Direct582Data.r7_exact]
 change D6Direct582Data.rowAt 7 j=_
 rw [D6Direct582SourceAll.rowAt_source 7 j (by decide) hj]
 rfl
#print axioms source7
theorem source8 (j:Nat)(hj:j<45):rowAt 8 j=sourceRow 8 j:=by
 unfold rowAt
 rw [r8_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r8=_
 rw [←D6Direct582Data.r8_exact]
 change D6Direct582Data.rowAt 8 j=_
 rw [D6Direct582SourceAll.rowAt_source 8 j (by decide) hj]
 rfl
#print axioms source8
end D6Direct583SourceRows
