import D6Direct529SourceReuseCore
import D6Direct568Source
namespace D6Direct568SourceRows
open D6Direct568Data D6Direct568Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part6 : (rows[6]?.getD []).filter (fun z=>keepCol 13 2 z.1) =
    (D6Direct567Data.rows[6]?.getD []).map (fun z=>(newCol 13 2 z.1,z.2)) := by
 rw [r6_exact,D6Direct567Data.r6_exact]
 decide +kernel
theorem new6 (j:Fin 3):rowAt 6 (hole 13 2 j.val)=sourceRow 6 (hole 13 2 j.val):=by
 unfold rowAt
 rw [r6_exact]
 revert j;decide +kernel
theorem widened6 (j:Nat)(hj:j<36):sourceRow 6 (newCol 13 2 j)=D6Direct567Source.sourceRow 6 j:=by
 have H:=D6Direct568Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 13 2 j)=D6Direct567Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 13 2 j); let f:=RR1296RawMotherExtract.numerator 2 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct567Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source6 (j:Nat)(hj:j<39):rowAt 6 j=sourceRow 6 j:=by
 rcases hole_or_old 13 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 13 2) (newCol 13 2 k) (keep_old 13 2 k (by decide) hk) (rows[6]?.getD [])
   unfold rowAt
   rw [←E,part6,lookup_map_injective (newCol 13 2) (newCol_injective 13 2)]
   change D6Direct567Data.rowAt 6 k=_
   rw [D6Direct567SourceAll.rowAt_source 6 k (by decide) hk]
   exact (widened6 k hk).symm
 · rw [←he];exact new6 ⟨k,hk⟩
#print axioms part6
#print axioms new6
#print axioms widened6
#print axioms source6
theorem part7 : (rows[7]?.getD []).filter (fun z=>keepCol 13 2 z.1) =
    (D6Direct567Data.rows[7]?.getD []).map (fun z=>(newCol 13 2 z.1,z.2)) := by
 rw [r7_exact,D6Direct567Data.r7_exact]
 decide +kernel
theorem new7 (j:Fin 3):rowAt 7 (hole 13 2 j.val)=sourceRow 7 (hole 13 2 j.val):=by
 unfold rowAt
 rw [r7_exact]
 revert j;decide +kernel
theorem widened7 (j:Nat)(hj:j<36):sourceRow 7 (newCol 13 2 j)=D6Direct567Source.sourceRow 7 j:=by
 have H:=D6Direct568Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 13 2 j)=D6Direct567Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 13 2 j); let f:=RR1296RawMotherExtract.numerator 2 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct567Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source7 (j:Nat)(hj:j<39):rowAt 7 j=sourceRow 7 j:=by
 rcases hole_or_old 13 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 13 2) (newCol 13 2 k) (keep_old 13 2 k (by decide) hk) (rows[7]?.getD [])
   unfold rowAt
   rw [←E,part7,lookup_map_injective (newCol 13 2) (newCol_injective 13 2)]
   change D6Direct567Data.rowAt 7 k=_
   rw [D6Direct567SourceAll.rowAt_source 7 k (by decide) hk]
   exact (widened7 k hk).symm
 · rw [←he];exact new7 ⟨k,hk⟩
#print axioms part7
#print axioms new7
#print axioms widened7
#print axioms source7
theorem part8 : (rows[8]?.getD []).filter (fun z=>keepCol 13 2 z.1) =
    (D6Direct567Data.rows[8]?.getD []).map (fun z=>(newCol 13 2 z.1,z.2)) := by
 rw [r8_exact,D6Direct567Data.r8_exact]
 decide +kernel
theorem new8 (j:Fin 3):rowAt 8 (hole 13 2 j.val)=sourceRow 8 (hole 13 2 j.val):=by
 unfold rowAt
 rw [r8_exact]
 revert j;decide +kernel
theorem widened8 (j:Nat)(hj:j<36):sourceRow 8 (newCol 13 2 j)=D6Direct567Source.sourceRow 8 j:=by
 have H:=D6Direct568Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 13 2 j)=D6Direct567Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 13 2 j); let f:=RR1296RawMotherExtract.numerator 2 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct567Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source8 (j:Nat)(hj:j<39):rowAt 8 j=sourceRow 8 j:=by
 rcases hole_or_old 13 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 13 2) (newCol 13 2 k) (keep_old 13 2 k (by decide) hk) (rows[8]?.getD [])
   unfold rowAt
   rw [←E,part8,lookup_map_injective (newCol 13 2) (newCol_injective 13 2)]
   change D6Direct567Data.rowAt 8 k=_
   rw [D6Direct567SourceAll.rowAt_source 8 k (by decide) hk]
   exact (widened8 k hk).symm
 · rw [←he];exact new8 ⟨k,hk⟩
#print axioms part8
#print axioms new8
#print axioms widened8
#print axioms source8
end D6Direct568SourceRows
