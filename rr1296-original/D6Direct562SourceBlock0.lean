import D6Direct562Source
namespace D6Direct562SourceRows
open D6Direct562Data D6Direct562Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part0 : (rows[0]?.getD []).filter (fun z=>keepCol 18 1 z.1) =
    (D6Direct536Data.rows[0]?.getD []).map (fun z=>(newCol 18 1 z.1,z.2)) := by
 rw [r0_exact,D6Direct536Data.r0_exact]
 decide +kernel
theorem new0 (j:Fin 3):rowAt 0 (hole 18 1 j.val)=sourceRow 0 (hole 18 1 j.val):=by
 unfold rowAt
 rw [r0_exact]
 revert j;decide +kernel
theorem widened0 (j:Nat)(hj:j<51):sourceRow 0 (newCol 18 1 j)=D6Direct536Source.sourceRow 0 j:=by
 have H:=D6Direct562Source.fast_widen 1 j hj
 change fastColumn 1 (newCol 18 1 j)=D6Direct536Source.fastColumn 1 j at H
 change (let c:=fastColumn 1 (newCol 18 1 j); let f:=RR1296RawMotherExtract.numerator 1 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 1 j;let f:=RR1296RawMotherExtract.numerator 1 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source0 (j:Nat)(hj:j<54):rowAt 0 j=sourceRow 0 j:=by
 rcases hole_or_old 18 1 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 1) (newCol 18 1 k) (keep_old 18 1 k (by decide) hk) (rows[0]?.getD [])
   unfold rowAt
   rw [←E,part0,lookup_map_injective (newCol 18 1) (newCol_injective 18 1)]
   change D6Direct536Data.rowAt 0 k=_
   rw [D6Direct536OriginalDense.rowAt_source 0 k (by decide) hk]
   exact (widened0 k hk).symm
 · rw [←he];exact new0 ⟨k,hk⟩
#print axioms part0
#print axioms new0
#print axioms widened0
#print axioms source0
theorem part1 : (rows[1]?.getD []).filter (fun z=>keepCol 18 1 z.1) =
    (D6Direct536Data.rows[1]?.getD []).map (fun z=>(newCol 18 1 z.1,z.2)) := by
 rw [r1_exact,D6Direct536Data.r1_exact]
 decide +kernel
theorem new1 (j:Fin 3):rowAt 1 (hole 18 1 j.val)=sourceRow 1 (hole 18 1 j.val):=by
 unfold rowAt
 rw [r1_exact]
 revert j;decide +kernel
theorem widened1 (j:Nat)(hj:j<51):sourceRow 1 (newCol 18 1 j)=D6Direct536Source.sourceRow 1 j:=by
 have H:=D6Direct562Source.fast_widen 1 j hj
 change fastColumn 1 (newCol 18 1 j)=D6Direct536Source.fastColumn 1 j at H
 change (let c:=fastColumn 1 (newCol 18 1 j); let f:=RR1296RawMotherExtract.numerator 1 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 1 j;let f:=RR1296RawMotherExtract.numerator 1 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source1 (j:Nat)(hj:j<54):rowAt 1 j=sourceRow 1 j:=by
 rcases hole_or_old 18 1 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 1) (newCol 18 1 k) (keep_old 18 1 k (by decide) hk) (rows[1]?.getD [])
   unfold rowAt
   rw [←E,part1,lookup_map_injective (newCol 18 1) (newCol_injective 18 1)]
   change D6Direct536Data.rowAt 1 k=_
   rw [D6Direct536OriginalDense.rowAt_source 1 k (by decide) hk]
   exact (widened1 k hk).symm
 · rw [←he];exact new1 ⟨k,hk⟩
#print axioms part1
#print axioms new1
#print axioms widened1
#print axioms source1
theorem part2 : (rows[2]?.getD []).filter (fun z=>keepCol 18 1 z.1) =
    (D6Direct536Data.rows[2]?.getD []).map (fun z=>(newCol 18 1 z.1,z.2)) := by
 rw [r2_exact,D6Direct536Data.r2_exact]
 decide +kernel
theorem new2 (j:Fin 3):rowAt 2 (hole 18 1 j.val)=sourceRow 2 (hole 18 1 j.val):=by
 unfold rowAt
 rw [r2_exact]
 revert j;decide +kernel
theorem widened2 (j:Nat)(hj:j<51):sourceRow 2 (newCol 18 1 j)=D6Direct536Source.sourceRow 2 j:=by
 have H:=D6Direct562Source.fast_widen 1 j hj
 change fastColumn 1 (newCol 18 1 j)=D6Direct536Source.fastColumn 1 j at H
 change (let c:=fastColumn 1 (newCol 18 1 j); let f:=RR1296RawMotherExtract.numerator 1 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 1 j;let f:=RR1296RawMotherExtract.numerator 1 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source2 (j:Nat)(hj:j<54):rowAt 2 j=sourceRow 2 j:=by
 rcases hole_or_old 18 1 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 1) (newCol 18 1 k) (keep_old 18 1 k (by decide) hk) (rows[2]?.getD [])
   unfold rowAt
   rw [←E,part2,lookup_map_injective (newCol 18 1) (newCol_injective 18 1)]
   change D6Direct536Data.rowAt 2 k=_
   rw [D6Direct536OriginalDense.rowAt_source 2 k (by decide) hk]
   exact (widened2 k hk).symm
 · rw [←he];exact new2 ⟨k,hk⟩
#print axioms part2
#print axioms new2
#print axioms widened2
#print axioms source2
end D6Direct562SourceRows
