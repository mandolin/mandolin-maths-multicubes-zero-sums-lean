import D6Direct582Source
namespace D6Direct582SourceRows
open D6Direct582Data D6Direct582Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part15 : (rows[15]?.getD []).filter (fun z=>keepCol 15 5 z.1) =
 (D6Direct575Data.rows[17]?.getD []).map (fun z=>(newCol 15 5 z.1,z.2)) := by
 rw [r15_exact,D6Direct575Data.r17_exact]
 decide +kernel
theorem new15 (j:Fin 3):rowAt 15 (hole 15 5 j.val)=sourceRow 15 (hole 15 5 j.val):=by
 unfold rowAt
 rw [r15_exact]
 revert j;decide +kernel
theorem widened15 (j:Nat)(hj:j<42):sourceRow 15 (newCol 15 5 j)=D6Direct575Source.sourceRow 17 j:=by
 have H:=D6Direct580Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 15 5 j)=D6Direct575Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 15 5 j); let f:=RR1296RawMotherExtract.numerator 5 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct575Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source15 (j:Nat)(hj:j<45):rowAt 15 j=sourceRow 15 j:=by
 rcases hole_or_old 15 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 15 5) (newCol 15 5 k) (keep_old 15 5 k (by decide) hk) (rows[15]?.getD [])
   unfold rowAt
   rw [←E,part15,lookup_map_injective (newCol 15 5) (newCol_injective 15 5)]
   change D6Direct575Data.rowAt 17 k=_
   rw [D6Direct575SourceAll.rowAt_source 17 k (by decide) hk]
   exact (widened15 k hk).symm
 · rw [←he];exact new15 ⟨k,hk⟩
#print axioms part15
#print axioms new15
#print axioms widened15
#print axioms source15
theorem source16 (j:Nat)(hj:j<45):rowAt 16 j=sourceRow 16 j:=by
 unfold rowAt
 rw [r16_exact]
 change D6Direct522Data.lookup j D6Direct581Data.r16=_
 rw [←D6Direct581Data.r16_exact]
 change D6Direct581Data.rowAt 16 j=_
 rw [D6Direct581SourceAll.rowAt_source 16 j (by decide) hj]
 rfl
#print axioms source16
theorem source17 (j:Nat)(hj:j<45):rowAt 17 j=sourceRow 17 j:=by
 unfold rowAt
 rw [r17_exact]
 change D6Direct522Data.lookup j D6Direct581Data.r17=_
 rw [←D6Direct581Data.r17_exact]
 change D6Direct581Data.rowAt 17 j=_
 rw [D6Direct581SourceAll.rowAt_source 17 j (by decide) hj]
 rfl
#print axioms source17
end D6Direct582SourceRows
