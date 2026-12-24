import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part12 : (rows[12]?.getD []).filter (fun z=>keepCol 17 5 z.1) =
    (D6Direct535Data.rows[11]?.getD []).map (fun z=>(newCol 17 5 z.1,z.2)) := by
 rw [r12_exact,D6Direct535Data.r11_exact]
 decide +kernel
theorem new12 (j:Fin 3):rowAt 12 (hole 17 5 j.val)=sourceRow 12 (hole 17 5 j.val):=by
 unfold rowAt
 rw [r12_exact]
 revert j;decide +kernel
theorem widened12 (j:Nat)(hj:j<48):sourceRow 12 (newCol 17 5 j)=D6Direct535Source.sourceRow 11 j:=by
 have H:=D6Direct536Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 17 5 j)=D6Direct535Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 17 5 j); let f:=RR1296RawMotherExtract.numerator 5 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct535Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source12 (j:Nat)(hj:j<51):rowAt 12 j=sourceRow 12 j:=by
 rcases hole_or_old 17 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 5) (newCol 17 5 k) (keep_old 17 5 k (by decide) hk) (rows[12]?.getD [])
   unfold rowAt
   rw [←E,part12,lookup_map_injective (newCol 17 5) (newCol_injective 17 5)]
   change D6Direct535Data.rowAt 11 k=_
   rw [D6Direct535OriginalDense.rowAt_source 11 k (by decide) hk]
   exact (widened12 k hk).symm
 · rw [←he];exact new12 ⟨k,hk⟩
#print axioms part12
#print axioms new12
#print axioms widened12
#print axioms source12
end D6Direct536SourceRows
