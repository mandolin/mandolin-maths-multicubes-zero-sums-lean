import D6Direct563Source
namespace D6Direct563SourceRows
open D6Direct563Data D6Direct563Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part10 : (rows[10]?.getD []).filter (fun z=>keepCol 18 4 z.1) =
    (D6Direct536Data.rows[10]?.getD []).map (fun z=>(newCol 18 4 z.1,z.2)) := by
 rw [r10_exact,D6Direct536Data.r10_exact]
 decide +kernel
theorem new10 (j:Fin 3):rowAt 10 (hole 18 4 j.val)=sourceRow 10 (hole 18 4 j.val):=by
 unfold rowAt
 rw [r10_exact]
 revert j;decide +kernel
theorem widened10 (j:Nat)(hj:j<51):sourceRow 10 (newCol 18 4 j)=D6Direct536Source.sourceRow 10 j:=by
 have H:=D6Direct563Source.fast_widen 4 j hj
 change fastColumn 4 (newCol 18 4 j)=D6Direct536Source.fastColumn 4 j at H
 change (let c:=fastColumn 4 (newCol 18 4 j); let f:=RR1296RawMotherExtract.numerator 4 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 4 j;let f:=RR1296RawMotherExtract.numerator 4 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source10 (j:Nat)(hj:j<54):rowAt 10 j=sourceRow 10 j:=by
 rcases hole_or_old 18 4 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 4) (newCol 18 4 k) (keep_old 18 4 k (by decide) hk) (rows[10]?.getD [])
   unfold rowAt
   rw [←E,part10,lookup_map_injective (newCol 18 4) (newCol_injective 18 4)]
   change D6Direct536Data.rowAt 10 k=_
   rw [D6Direct536OriginalDense.rowAt_source 10 k (by decide) hk]
   exact (widened10 k hk).symm
 · rw [←he];exact new10 ⟨k,hk⟩
#print axioms part10
#print axioms new10
#print axioms widened10
#print axioms source10
end D6Direct563SourceRows
