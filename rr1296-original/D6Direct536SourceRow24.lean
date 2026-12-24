import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part24 : (rows[24]?.getD []).filter (fun z=>keepCol 17 7 z.1) =
    (D6Direct535Data.rows[23]?.getD []).map (fun z=>(newCol 17 7 z.1,z.2)) := by
 rw [r24_exact,D6Direct535Data.r23_exact]
 decide +kernel
theorem new24 (j:Fin 3):rowAt 24 (hole 17 7 j.val)=sourceRow 24 (hole 17 7 j.val):=by
 unfold rowAt
 rw [r24_exact]
 revert j;decide +kernel
theorem widened24 (j:Nat)(hj:j<48):sourceRow 24 (newCol 17 7 j)=D6Direct535Source.sourceRow 23 j:=by
 have H:=D6Direct536Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 17 7 j)=D6Direct535Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 17 7 j); let f:=RR1296RawMotherExtract.numerator 7 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct535Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source24 (j:Nat)(hj:j<51):rowAt 24 j=sourceRow 24 j:=by
 rcases hole_or_old 17 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 7) (newCol 17 7 k) (keep_old 17 7 k (by decide) hk) (rows[24]?.getD [])
   unfold rowAt
   rw [←E,part24,lookup_map_injective (newCol 17 7) (newCol_injective 17 7)]
   change D6Direct535Data.rowAt 23 k=_
   rw [D6Direct535OriginalDense.rowAt_source 23 k (by decide) hk]
   exact (widened24 k hk).symm
 · rw [←he];exact new24 ⟨k,hk⟩
#print axioms part24
#print axioms new24
#print axioms widened24
#print axioms source24
end D6Direct536SourceRows
