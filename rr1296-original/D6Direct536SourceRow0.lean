import D6Direct536Source
namespace D6Direct536SourceRows
open D6Direct536Data D6Direct536Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part0 : (rows[0]?.getD []).filter (fun z=>keepCol 17 1 z.1) =
    (D6Direct535Data.rows[0]?.getD []).map (fun z=>(newCol 17 1 z.1,z.2)) := by
 rw [r0_exact,D6Direct535Data.r0_exact]
 decide +kernel
theorem new0 (j:Fin 3):rowAt 0 (hole 17 1 j.val)=sourceRow 0 (hole 17 1 j.val):=by
 unfold rowAt
 rw [r0_exact]
 revert j;decide +kernel
theorem widened0 (j:Nat)(hj:j<48):sourceRow 0 (newCol 17 1 j)=D6Direct535Source.sourceRow 0 j:=by
 have H:=D6Direct536Source.fast_widen 1 j hj
 change fastColumn 1 (newCol 17 1 j)=D6Direct535Source.fastColumn 1 j at H
 change (let c:=fastColumn 1 (newCol 17 1 j); let f:=RR1296RawMotherExtract.numerator 1 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct535Source.fastColumn 1 j;let f:=RR1296RawMotherExtract.numerator 1 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source0 (j:Nat)(hj:j<51):rowAt 0 j=sourceRow 0 j:=by
 rcases hole_or_old 17 1 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 17 1) (newCol 17 1 k) (keep_old 17 1 k (by decide) hk) (rows[0]?.getD [])
   unfold rowAt
   rw [←E,part0,lookup_map_injective (newCol 17 1) (newCol_injective 17 1)]
   change D6Direct535Data.rowAt 0 k=_
   rw [D6Direct535OriginalDense.rowAt_source 0 k (by decide) hk]
   exact (widened0 k hk).symm
 · rw [←he];exact new0 ⟨k,hk⟩
#print axioms part0
#print axioms new0
#print axioms widened0
#print axioms source0
end D6Direct536SourceRows
