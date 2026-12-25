import D6Direct581Source
namespace D6Direct581SourceRows
open D6Direct581Data D6Direct581Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source12 (j:Nat)(hj:j<45):rowAt 12 j=sourceRow 12 j:=by
 unfold rowAt
 rw [r12_exact]
 change D6Direct522Data.lookup j D6Direct580Data.r12=_
 rw [←D6Direct580Data.r12_exact]
 change D6Direct580Data.rowAt 12 j=_
 rw [D6Direct580SourceAll.rowAt_source 12 j (by decide) hj]
 rfl
#print axioms source12
theorem part13 : (rows[13]?.getD []).filter (fun z=>keepCol 15 4 z.1) =
 (D6Direct578Data.rows[13]?.getD []).map (fun z=>(newCol 15 4 z.1,z.2)) := by
 rw [r13_exact,D6Direct578Data.r13_exact]
 decide +kernel
theorem new13 (j:Fin 3):rowAt 13 (hole 15 4 j.val)=sourceRow 13 (hole 15 4 j.val):=by
 unfold rowAt
 rw [r13_exact]
 revert j;decide +kernel
theorem widened13 (j:Nat)(hj:j<42):sourceRow 13 (newCol 15 4 j)=D6Direct578Source.sourceRow 13 j:=by
 have H:=D6Direct580Source.fast_widen 4 j hj
 change fastColumn 4 (newCol 15 4 j)=D6Direct578Source.fastColumn 4 j at H
 change (let c:=fastColumn 4 (newCol 15 4 j); let f:=RR1296RawMotherExtract.numerator 4 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct578Source.fastColumn 4 j;let f:=RR1296RawMotherExtract.numerator 4 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source13 (j:Nat)(hj:j<45):rowAt 13 j=sourceRow 13 j:=by
 rcases hole_or_old 15 4 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 15 4) (newCol 15 4 k) (keep_old 15 4 k (by decide) hk) (rows[13]?.getD [])
   unfold rowAt
   rw [←E,part13,lookup_map_injective (newCol 15 4) (newCol_injective 15 4)]
   change D6Direct578Data.rowAt 13 k=_
   rw [D6Direct578SourceAll.rowAt_source 13 k (by decide) hk]
   exact (widened13 k hk).symm
 · rw [←he];exact new13 ⟨k,hk⟩
#print axioms part13
#print axioms new13
#print axioms widened13
#print axioms source13
theorem source14 (j:Nat)(hj:j<45):rowAt 14 j=sourceRow 14 j:=by
 unfold rowAt
 rw [r14_exact]
 change D6Direct522Data.lookup j D6Direct580Data.r13=_
 rw [←D6Direct580Data.r13_exact]
 change D6Direct580Data.rowAt 13 j=_
 rw [D6Direct580SourceAll.rowAt_source 13 j (by decide) hj]
 rfl
#print axioms source14
end D6Direct581SourceRows
