import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part6 : (rows[6]?.getD []).filter (fun z=>keepCol 17 2 z.1) =
    (D6Direct535Data.rows[6]?.getD []).map (fun z=>(newCol 17 2 z.1,z.2)) := by
 rw [r6_exact,D6Direct535Data.r6_exact]
 decide +kernel
theorem new6 (j:Fin 3):rowAt 6 (hole 17 2 j.val)=sourceRow 6 (hole 17 2 j.val):=by
 unfold rowAt
 rw [r6_exact]
 revert j;decide +kernel
theorem widened6 (j:Nat)(hj:j<48):sourceRow 6 (newCol 17 2 j)=D6Direct535Source.sourceRow 6 j:=by
 have H:=D6Direct536Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 17 2 j)=D6Direct535Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 17 2 j); let f:=RR1296RawMotherExtract.numerator 2 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct535Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source6 (j:Nat)(hj:j<51):rowAt 6 j=sourceRow 6 j:=by
 rcases hole_or_old 17 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 2) (newCol 17 2 k) (keep_old 17 2 k (by decide) hk) (rows[6]?.getD [])
   unfold rowAt
   rw [←E,part6,lookup_map_injective (newCol 17 2) (newCol_injective 17 2)]
   change D6Direct535Data.rowAt 6 k=_
   rw [D6Direct535OriginalDense.rowAt_source 6 k (by decide) hk]
   exact (widened6 k hk).symm
 · rw [←he];exact new6 ⟨k,hk⟩
#print axioms part6
#print axioms new6
#print axioms widened6
#print axioms source6
end D6Direct536SourceRows
