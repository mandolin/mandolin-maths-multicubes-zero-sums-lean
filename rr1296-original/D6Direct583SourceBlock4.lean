import D6Direct583Source
namespace D6Direct583SourceRows
open D6Direct583Data D6Direct583Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source12 (j:Nat)(hj:j<45):rowAt 12 j=sourceRow 12 j:=by
 unfold rowAt
 rw [r12_exact]
 change D6Direct522Data.lookup j D6Direct581Data.r12=_
 rw [←D6Direct581Data.r12_exact]
 change D6Direct581Data.rowAt 12 j=_
 rw [D6Direct581SourceAll.rowAt_source 12 j (by decide) hj]
 rfl
#print axioms source12
theorem source13 (j:Nat)(hj:j<45):rowAt 13 j=sourceRow 13 j:=by
 unfold rowAt
 rw [r13_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r12=_
 rw [←D6Direct582Data.r12_exact]
 change D6Direct582Data.rowAt 12 j=_
 rw [D6Direct582SourceAll.rowAt_source 12 j (by decide) hj]
 rfl
#print axioms source13
theorem source14 (j:Nat)(hj:j<45):rowAt 14 j=sourceRow 14 j:=by
 unfold rowAt
 rw [r14_exact]
 change D6Direct522Data.lookup j D6Direct582Data.r13=_
 rw [←D6Direct582Data.r13_exact]
 change D6Direct582Data.rowAt 13 j=_
 rw [D6Direct582SourceAll.rowAt_source 13 j (by decide) hj]
 rfl
#print axioms source14
end D6Direct583SourceRows
