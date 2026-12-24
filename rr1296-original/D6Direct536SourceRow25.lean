import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part25 : (rows[25]?.getD []).filter (fun z=>keepCol 17 8 z.1) =
    (D6Direct534Data.rows[23]?.getD []).map (fun z=>(newCol 17 8 z.1,z.2)) := by
 rw [r25_exact,D6Direct534Data.r23_exact]
 decide +kernel
theorem new25 (j:Fin 3):rowAt 25 (hole 17 8 j.val)=sourceRow 25 (hole 17 8 j.val):=by
 unfold rowAt
 rw [r25_exact]
 revert j;decide +kernel
theorem widened25 (j:Nat)(hj:j<48):sourceRow 25 (newCol 17 8 j)=D6Direct534Source.sourceRow 23 j:=by
 have H:=D6Direct536Source.fast_widen 8 j hj
 change fastColumn 8 (newCol 17 8 j)=D6Direct534Source.fastColumn 8 j at H
 change (let c:=fastColumn 8 (newCol 17 8 j); let f:=RR1296RawMotherExtract.numerator 8 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct534Source.fastColumn 8 j;let f:=RR1296RawMotherExtract.numerator 8 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source25 (j:Nat)(hj:j<51):rowAt 25 j=sourceRow 25 j:=by
 rcases hole_or_old 17 8 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 8) (newCol 17 8 k) (keep_old 17 8 k (by decide) hk) (rows[25]?.getD [])
   unfold rowAt
   rw [←E,part25,lookup_map_injective (newCol 17 8) (newCol_injective 17 8)]
   change D6Direct534Data.rowAt 23 k=_
   rw [D6Direct534OriginalDense.rowAt_source 23 k (by decide) hk]
   exact (widened25 k hk).symm
 · rw [←he];exact new25 ⟨k,hk⟩
#print axioms part25
#print axioms new25
#print axioms widened25
#print axioms source25
end D6Direct536SourceRows
