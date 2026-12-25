import D6Direct581Source
namespace D6Direct581SourceRows
open D6Direct581Data D6Direct581Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source18 (j:Nat)(hj:j<45):rowAt 18 j=sourceRow 18 j:=by
 unfold rowAt
 rw [r18_exact]
 change D6Direct522Data.lookup j D6Direct580Data.r17=_
 rw [←D6Direct580Data.r17_exact]
 change D6Direct580Data.rowAt 17 j=_
 rw [D6Direct580SourceAll.rowAt_source 17 j (by decide) hj]
 rfl
#print axioms source18
theorem source19 (j:Nat)(hj:j<45):rowAt 19 j=sourceRow 19 j:=by
 unfold rowAt
 rw [r19_exact]
 change D6Direct522Data.lookup j D6Direct580Data.r18=_
 rw [←D6Direct580Data.r18_exact]
 change D6Direct580Data.rowAt 18 j=_
 rw [D6Direct580SourceAll.rowAt_source 18 j (by decide) hj]
 rfl
#print axioms source19
theorem source20 (j:Nat)(hj:j<45):rowAt 20 j=sourceRow 20 j:=by
 unfold rowAt
 rw [r20_exact]
 change D6Direct522Data.lookup j D6Direct580Data.r19=_
 rw [←D6Direct580Data.r19_exact]
 change D6Direct580Data.rowAt 19 j=_
 rw [D6Direct580SourceAll.rowAt_source 19 j (by decide) hj]
 rfl
#print axioms source20
end D6Direct581SourceRows
