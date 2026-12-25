import D6Direct529SourceReuseCore
import D6Direct568Source
namespace D6Direct568SourceRows
open D6Direct568Data D6Direct568Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part0 : (rows[0]?.getD []).filter (fun z=>keepCol 13 0 z.1) =
    (D6Direct567Data.rows[0]?.getD []).map (fun z=>(newCol 13 0 z.1,z.2)) := by
 rw [r0_exact,D6Direct567Data.r0_exact]
 decide +kernel
theorem new0 (j:Fin 3):rowAt 0 (hole 13 0 j.val)=sourceRow 0 (hole 13 0 j.val):=by
 unfold rowAt
 rw [r0_exact]
 revert j;decide +kernel
theorem widened0 (j:Nat)(hj:j<36):sourceRow 0 (newCol 13 0 j)=D6Direct567Source.sourceRow 0 j:=by
 have H:=D6Direct568Source.fast_widen 0 j hj
 change fastColumn 0 (newCol 13 0 j)=D6Direct567Source.fastColumn 0 j at H
 change (let c:=fastColumn 0 (newCol 13 0 j); let f:=RR1296RawMotherExtract.numerator 0 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct567Source.fastColumn 0 j;let f:=RR1296RawMotherExtract.numerator 0 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source0 (j:Nat)(hj:j<39):rowAt 0 j=sourceRow 0 j:=by
 rcases hole_or_old 13 0 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 13 0) (newCol 13 0 k) (keep_old 13 0 k (by decide) hk) (rows[0]?.getD [])
   unfold rowAt
   rw [←E,part0,lookup_map_injective (newCol 13 0) (newCol_injective 13 0)]
   change D6Direct567Data.rowAt 0 k=_
   rw [D6Direct567SourceAll.rowAt_source 0 k (by decide) hk]
   exact (widened0 k hk).symm
 · rw [←he];exact new0 ⟨k,hk⟩
#print axioms part0
#print axioms new0
#print axioms widened0
#print axioms source0
theorem part1 : (rows[1]?.getD []).filter (fun z=>keepCol 13 0 z.1) =
    (D6Direct567Data.rows[1]?.getD []).map (fun z=>(newCol 13 0 z.1,z.2)) := by
 rw [r1_exact,D6Direct567Data.r1_exact]
 decide +kernel
theorem new1 (j:Fin 3):rowAt 1 (hole 13 0 j.val)=sourceRow 1 (hole 13 0 j.val):=by
 unfold rowAt
 rw [r1_exact]
 revert j;decide +kernel
theorem widened1 (j:Nat)(hj:j<36):sourceRow 1 (newCol 13 0 j)=D6Direct567Source.sourceRow 1 j:=by
 have H:=D6Direct568Source.fast_widen 0 j hj
 change fastColumn 0 (newCol 13 0 j)=D6Direct567Source.fastColumn 0 j at H
 change (let c:=fastColumn 0 (newCol 13 0 j); let f:=RR1296RawMotherExtract.numerator 0 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct567Source.fastColumn 0 j;let f:=RR1296RawMotherExtract.numerator 0 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source1 (j:Nat)(hj:j<39):rowAt 1 j=sourceRow 1 j:=by
 rcases hole_or_old 13 0 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 13 0) (newCol 13 0 k) (keep_old 13 0 k (by decide) hk) (rows[1]?.getD [])
   unfold rowAt
   rw [←E,part1,lookup_map_injective (newCol 13 0) (newCol_injective 13 0)]
   change D6Direct567Data.rowAt 1 k=_
   rw [D6Direct567SourceAll.rowAt_source 1 k (by decide) hk]
   exact (widened1 k hk).symm
 · rw [←he];exact new1 ⟨k,hk⟩
#print axioms part1
#print axioms new1
#print axioms widened1
#print axioms source1
theorem part2 : (rows[2]?.getD []).filter (fun z=>keepCol 13 0 z.1) =
    (D6Direct567Data.rows[2]?.getD []).map (fun z=>(newCol 13 0 z.1,z.2)) := by
 rw [r2_exact,D6Direct567Data.r2_exact]
 decide +kernel
theorem new2 (j:Fin 3):rowAt 2 (hole 13 0 j.val)=sourceRow 2 (hole 13 0 j.val):=by
 unfold rowAt
 rw [r2_exact]
 revert j;decide +kernel
theorem widened2 (j:Nat)(hj:j<36):sourceRow 2 (newCol 13 0 j)=D6Direct567Source.sourceRow 2 j:=by
 have H:=D6Direct568Source.fast_widen 0 j hj
 change fastColumn 0 (newCol 13 0 j)=D6Direct567Source.fastColumn 0 j at H
 change (let c:=fastColumn 0 (newCol 13 0 j); let f:=RR1296RawMotherExtract.numerator 0 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct567Source.fastColumn 0 j;let f:=RR1296RawMotherExtract.numerator 0 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source2 (j:Nat)(hj:j<39):rowAt 2 j=sourceRow 2 j:=by
 rcases hole_or_old 13 0 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 13 0) (newCol 13 0 k) (keep_old 13 0 k (by decide) hk) (rows[2]?.getD [])
   unfold rowAt
   rw [←E,part2,lookup_map_injective (newCol 13 0) (newCol_injective 13 0)]
   change D6Direct567Data.rowAt 2 k=_
   rw [D6Direct567SourceAll.rowAt_source 2 k (by decide) hk]
   exact (widened2 k hk).symm
 · rw [←he];exact new2 ⟨k,hk⟩
#print axioms part2
#print axioms new2
#print axioms widened2
#print axioms source2
end D6Direct568SourceRows
