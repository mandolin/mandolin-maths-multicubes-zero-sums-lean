import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part22 : (rows[22]?.getD []).filter (fun z=>keepCol 17 7 z.1) =
    (D6Direct535Data.rows[21]?.getD []).map (fun z=>(newCol 17 7 z.1,z.2)) := by
 rw [r22_exact,D6Direct535Data.r21_exact]
 decide +kernel
theorem new22 (j:Fin 3):rowAt 22 (hole 17 7 j.val)=sourceRow 22 (hole 17 7 j.val):=by
 unfold rowAt
 rw [r22_exact]
 revert j;decide +kernel
theorem widened22 (j:Nat)(hj:j<48):sourceRow 22 (newCol 17 7 j)=D6Direct535Source.sourceRow 21 j:=by
 have H:=D6Direct536Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 17 7 j)=D6Direct535Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 17 7 j); let f:=RR1296RawMotherExtract.numerator 7 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct535Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source22 (j:Nat)(hj:j<51):rowAt 22 j=sourceRow 22 j:=by
 rcases hole_or_old 17 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 7) (newCol 17 7 k) (keep_old 17 7 k (by decide) hk) (rows[22]?.getD [])
   unfold rowAt
   rw [←E,part22,lookup_map_injective (newCol 17 7) (newCol_injective 17 7)]
   change D6Direct535Data.rowAt 21 k=_
   rw [D6Direct535OriginalDense.rowAt_source 21 k (by decide) hk]
   exact (widened22 k hk).symm
 · rw [←he];exact new22 ⟨k,hk⟩
#print axioms part22
#print axioms new22
#print axioms widened22
#print axioms source22
end D6Direct536SourceRows
