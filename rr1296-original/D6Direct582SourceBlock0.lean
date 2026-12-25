import D6Direct582Source
namespace D6Direct582SourceRows
open D6Direct582Data D6Direct582Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source0 (j:Nat)(hj:j<45):rowAt 0 j=sourceRow 0 j:=by
 unfold rowAt
 rw [r0_exact]
 change D6Direct522Data.lookup j D6Direct581Data.r0=_
 rw [←D6Direct581Data.r0_exact]
 change D6Direct581Data.rowAt 0 j=_
 rw [D6Direct581SourceAll.rowAt_source 0 j (by decide) hj]
 rfl
#print axioms source0
theorem source1 (j:Nat)(hj:j<45):rowAt 1 j=sourceRow 1 j:=by
 unfold rowAt
 rw [r1_exact]
 change D6Direct522Data.lookup j D6Direct581Data.r1=_
 rw [←D6Direct581Data.r1_exact]
 change D6Direct581Data.rowAt 1 j=_
 rw [D6Direct581SourceAll.rowAt_source 1 j (by decide) hj]
 rfl
#print axioms source1
theorem source2 (j:Nat)(hj:j<45):rowAt 2 j=sourceRow 2 j:=by
 unfold rowAt
 rw [r2_exact]
 change D6Direct522Data.lookup j D6Direct581Data.r2=_
 rw [←D6Direct581Data.r2_exact]
 change D6Direct581Data.rowAt 2 j=_
 rw [D6Direct581SourceAll.rowAt_source 2 j (by decide) hj]
 rfl
#print axioms source2
end D6Direct582SourceRows
