import D6Direct542Source
import D6Direct529SourceReuseCore
namespace D6Direct542SourceRows
open D6Direct542Data D6Direct542Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part15 : (rows[15]?.getD []).filter (fun z=>keepCol 15 7 z.1) =
    (D6Direct541Data.rows[14]?.getD []).map (fun z=>(newCol 15 7 z.1,z.2)) := by
 rw [r15_exact,D6Direct541Data.r14_exact]
 decide +kernel
theorem new15 (j:Fin 3):rowAt 15 (hole 15 7 j.val)=sourceRow 15 (hole 15 7 j.val):=by
 unfold rowAt
 rw [r15_exact]
 revert j;decide +kernel
theorem widened15 (j:Nat)(hj:j<42):sourceRow 15 (newCol 15 7 j)=D6Direct541Source.sourceRow 14 j:=by
 have H:=D6Direct542Source.fast_widen0 j hj
 change (let c:=fastColumn 7 (newCol 15 7 j); let f:=RR1296RawMotherExtract.numerator 7 4 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct541Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 4 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source15 (j:Nat)(hj:j<45):rowAt 15 j=sourceRow 15 j:=by
 rcases hole_or_old 15 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 15 7) (newCol 15 7 k) (keep_old 15 7 k (by decide) hk) (rows[15]?.getD [])
   unfold rowAt
   rw [←E,part15,lookup_map_injective (newCol 15 7) (newCol_injective 15 7)]
   change D6Direct541Data.rowAt 14 k=_
   rw [D6Direct541Source.rowAt_source 14 k (by decide) hk]
   exact (widened15 k hk).symm
 · rw [←he];exact new15 ⟨k,hk⟩
#print axioms part15
#print axioms new15
#print axioms widened15
#print axioms source15
end D6Direct542SourceRows
