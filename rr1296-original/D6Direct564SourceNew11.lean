import D6Direct564Source
namespace D6Direct564SourceRows
open D6Direct564Data D6Direct564Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part11 : (rows[11]?.getD []).filter (fun z=>keepCol 18 5 z.1) =
    (D6Direct537Data.rows[11]?.getD []).map (fun z=>(newCol 18 5 z.1,z.2)) := by
 rw [r11_exact,D6Direct537Data.r11_exact]
 decide +kernel
theorem new11 (j:Fin 3):rowAt 11 (hole 18 5 j.val)=sourceRow 11 (hole 18 5 j.val):=by
 unfold rowAt
 rw [r11_exact]
 revert j;decide +kernel
theorem widened11 (j:Nat)(hj:j<51):sourceRow 11 (newCol 18 5 j)=D6Direct537Source.sourceRow 11 j:=by
 have H:=D6Direct564Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 18 5 j)=D6Direct537Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 18 5 j); let f:=RR1296RawMotherExtract.numerator 5 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct537Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source11 (j:Nat)(hj:j<54):rowAt 11 j=sourceRow 11 j:=by
 rcases hole_or_old 18 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 5) (newCol 18 5 k) (keep_old 18 5 k (by decide) hk) (rows[11]?.getD [])
   unfold rowAt
   rw [←E,part11,lookup_map_injective (newCol 18 5) (newCol_injective 18 5)]
   change D6Direct537Data.rowAt 11 k=_
   rw [D6Direct537SourceAll.rowAt_source 11 k (by decide) hk]
   exact (widened11 k hk).symm
 · rw [←he];exact new11 ⟨k,hk⟩
#print axioms part11
#print axioms new11
#print axioms widened11
#print axioms source11
end D6Direct564SourceRows
