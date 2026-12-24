import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part13 : (rows[13]?.getD []).filter (fun z=>keepCol 17 6 z.1) =
    (D6Direct535Data.rows[12]?.getD []).map (fun z=>(newCol 17 6 z.1,z.2)) := by
 rw [r13_exact,D6Direct535Data.r12_exact]
 decide +kernel
theorem new13 (j:Fin 3):rowAt 13 (hole 17 6 j.val)=sourceRow 13 (hole 17 6 j.val):=by
 unfold rowAt
 rw [r13_exact]
 revert j;decide +kernel
theorem widened13 (j:Nat)(hj:j<48):sourceRow 13 (newCol 17 6 j)=D6Direct535Source.sourceRow 12 j:=by
 have H:=D6Direct536Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 17 6 j)=D6Direct535Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 17 6 j); let f:=RR1296RawMotherExtract.numerator 6 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct535Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source13 (j:Nat)(hj:j<51):rowAt 13 j=sourceRow 13 j:=by
 rcases hole_or_old 17 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 6) (newCol 17 6 k) (keep_old 17 6 k (by decide) hk) (rows[13]?.getD [])
   unfold rowAt
   rw [←E,part13,lookup_map_injective (newCol 17 6) (newCol_injective 17 6)]
   change D6Direct535Data.rowAt 12 k=_
   rw [D6Direct535OriginalDense.rowAt_source 12 k (by decide) hk]
   exact (widened13 k hk).symm
 · rw [←he];exact new13 ⟨k,hk⟩
#print axioms part13
#print axioms new13
#print axioms widened13
#print axioms source13
end D6Direct536SourceRows
