import D6Direct582Source
namespace D6Direct582SourceRows
open D6Direct582Data D6Direct582Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source12 (j:Nat)(hj:j<45):rowAt 12 j=sourceRow 12 j:=by
 unfold rowAt
 rw [r12_exact]
 change D6Direct522Data.lookup j D6Direct581Data.r14=_
 rw [←D6Direct581Data.r14_exact]
 change D6Direct581Data.rowAt 14 j=_
 rw [D6Direct581SourceAll.rowAt_source 14 j (by decide) hj]
 rfl
#print axioms source12
theorem source13 (j:Nat)(hj:j<45):rowAt 13 j=sourceRow 13 j:=by
 unfold rowAt
 rw [r13_exact]
 change D6Direct522Data.lookup j D6Direct581Data.r15=_
 rw [←D6Direct581Data.r15_exact]
 change D6Direct581Data.rowAt 15 j=_
 rw [D6Direct581SourceAll.rowAt_source 15 j (by decide) hj]
 rfl
#print axioms source13
theorem part14 : (rows[14]?.getD []).filter (fun z=>keepCol 15 5 z.1) =
 (D6Direct575Data.rows[16]?.getD []).map (fun z=>(newCol 15 5 z.1,z.2)) := by
 rw [r14_exact,D6Direct575Data.r16_exact]
 decide +kernel
theorem new14 (j:Fin 3):rowAt 14 (hole 15 5 j.val)=sourceRow 14 (hole 15 5 j.val):=by
 unfold rowAt
 rw [r14_exact]
 revert j;decide +kernel
theorem widened14 (j:Nat)(hj:j<42):sourceRow 14 (newCol 15 5 j)=D6Direct575Source.sourceRow 16 j:=by
 have H:=D6Direct580Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 15 5 j)=D6Direct575Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 15 5 j); let f:=RR1296RawMotherExtract.numerator 5 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct575Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source14 (j:Nat)(hj:j<45):rowAt 14 j=sourceRow 14 j:=by
 rcases hole_or_old 15 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 15 5) (newCol 15 5 k) (keep_old 15 5 k (by decide) hk) (rows[14]?.getD [])
   unfold rowAt
   rw [←E,part14,lookup_map_injective (newCol 15 5) (newCol_injective 15 5)]
   change D6Direct575Data.rowAt 16 k=_
   rw [D6Direct575SourceAll.rowAt_source 16 k (by decide) hk]
   exact (widened14 k hk).symm
 · rw [←he];exact new14 ⟨k,hk⟩
#print axioms part14
#print axioms new14
#print axioms widened14
#print axioms source14
end D6Direct582SourceRows
