import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part9 : (rows[9]?.getD []).filter (fun z=>keepCol 17 4 z.1) =
    (D6Direct535Data.rows[9]?.getD []).map (fun z=>(newCol 17 4 z.1,z.2)) := by
 rw [r9_exact,D6Direct535Data.r9_exact]
 decide +kernel
theorem new9 (j:Fin 3):rowAt 9 (hole 17 4 j.val)=sourceRow 9 (hole 17 4 j.val):=by
 unfold rowAt
 rw [r9_exact]
 revert j;decide +kernel
theorem widened9 (j:Nat)(hj:j<48):sourceRow 9 (newCol 17 4 j)=D6Direct535Source.sourceRow 9 j:=by
 have H:=D6Direct536Source.fast_widen 4 j hj
 change fastColumn 4 (newCol 17 4 j)=D6Direct535Source.fastColumn 4 j at H
 change (let c:=fastColumn 4 (newCol 17 4 j); let f:=RR1296RawMotherExtract.numerator 4 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct535Source.fastColumn 4 j;let f:=RR1296RawMotherExtract.numerator 4 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source9 (j:Nat)(hj:j<51):rowAt 9 j=sourceRow 9 j:=by
 rcases hole_or_old 17 4 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 4) (newCol 17 4 k) (keep_old 17 4 k (by decide) hk) (rows[9]?.getD [])
   unfold rowAt
   rw [←E,part9,lookup_map_injective (newCol 17 4) (newCol_injective 17 4)]
   change D6Direct535Data.rowAt 9 k=_
   rw [D6Direct535OriginalDense.rowAt_source 9 k (by decide) hk]
   exact (widened9 k hk).symm
 · rw [←he];exact new9 ⟨k,hk⟩
#print axioms part9
#print axioms new9
#print axioms widened9
#print axioms source9
end D6Direct536SourceRows
