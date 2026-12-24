import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part5 : (rows[5]?.getD []).filter (fun z=>keepCol 17 2 z.1) =
    (D6Direct535Data.rows[5]?.getD []).map (fun z=>(newCol 17 2 z.1,z.2)) := by
 rw [r5_exact,D6Direct535Data.r5_exact]
 decide +kernel
theorem new5 (j:Fin 3):rowAt 5 (hole 17 2 j.val)=sourceRow 5 (hole 17 2 j.val):=by
 unfold rowAt
 rw [r5_exact]
 revert j;decide +kernel
theorem widened5 (j:Nat)(hj:j<48):sourceRow 5 (newCol 17 2 j)=D6Direct535Source.sourceRow 5 j:=by
 have H:=D6Direct536Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 17 2 j)=D6Direct535Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 17 2 j); let f:=RR1296RawMotherExtract.numerator 2 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct535Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source5 (j:Nat)(hj:j<51):rowAt 5 j=sourceRow 5 j:=by
 rcases hole_or_old 17 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 2) (newCol 17 2 k) (keep_old 17 2 k (by decide) hk) (rows[5]?.getD [])
   unfold rowAt
   rw [←E,part5,lookup_map_injective (newCol 17 2) (newCol_injective 17 2)]
   change D6Direct535Data.rowAt 5 k=_
   rw [D6Direct535OriginalDense.rowAt_source 5 k (by decide) hk]
   exact (widened5 k hk).symm
 · rw [←he];exact new5 ⟨k,hk⟩
#print axioms part5
#print axioms new5
#print axioms widened5
#print axioms source5
end D6Direct536SourceRows
