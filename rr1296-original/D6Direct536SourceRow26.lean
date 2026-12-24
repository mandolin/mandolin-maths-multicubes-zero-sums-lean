import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part26 : (rows[26]?.getD []).filter (fun z=>keepCol 17 8 z.1) =
    (D6Direct532Data.rows[23]?.getD []).map (fun z=>(newCol 17 8 z.1,z.2)) := by
 rw [r26_exact,D6Direct532Data.r23_exact]
 decide +kernel
theorem new26 (j:Fin 3):rowAt 26 (hole 17 8 j.val)=sourceRow 26 (hole 17 8 j.val):=by
 unfold rowAt
 rw [r26_exact]
 revert j;decide +kernel
theorem widened26 (j:Nat)(hj:j<48):sourceRow 26 (newCol 17 8 j)=D6Direct532Source.sourceRow 23 j:=by
 have H:=D6Direct536Source.fast_widen 8 j hj
 change fastColumn 8 (newCol 17 8 j)=D6Direct532Source.fastColumn 8 j at H
 change (let c:=fastColumn 8 (newCol 17 8 j); let f:=RR1296RawMotherExtract.numerator 8 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct532Source.fastColumn 8 j;let f:=RR1296RawMotherExtract.numerator 8 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source26 (j:Nat)(hj:j<51):rowAt 26 j=sourceRow 26 j:=by
 rcases hole_or_old 17 8 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 8) (newCol 17 8 k) (keep_old 17 8 k (by decide) hk) (rows[26]?.getD [])
   unfold rowAt
   rw [←E,part26,lookup_map_injective (newCol 17 8) (newCol_injective 17 8)]
   change D6Direct532Data.rowAt 23 k=_
   rw [D6Direct532OriginalDense.rowAt_source 23 k (by decide) hk]
   exact (widened26 k hk).symm
 · rw [←he];exact new26 ⟨k,hk⟩
#print axioms part26
#print axioms new26
#print axioms widened26
#print axioms source26
end D6Direct536SourceRows
