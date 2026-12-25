import D6Direct562Source
namespace D6Direct562SourceRows
open D6Direct562Data D6Direct562Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part3 : (rows[3]?.getD []).filter (fun z=>keepCol 18 2 z.1) =
    (D6Direct536Data.rows[3]?.getD []).map (fun z=>(newCol 18 2 z.1,z.2)) := by
 rw [r3_exact,D6Direct536Data.r3_exact]
 decide +kernel
theorem new3 (j:Fin 3):rowAt 3 (hole 18 2 j.val)=sourceRow 3 (hole 18 2 j.val):=by
 unfold rowAt
 rw [r3_exact]
 revert j;decide +kernel
theorem widened3 (j:Nat)(hj:j<51):sourceRow 3 (newCol 18 2 j)=D6Direct536Source.sourceRow 3 j:=by
 have H:=D6Direct562Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 18 2 j)=D6Direct536Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 18 2 j); let f:=RR1296RawMotherExtract.numerator 2 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source3 (j:Nat)(hj:j<54):rowAt 3 j=sourceRow 3 j:=by
 rcases hole_or_old 18 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 2) (newCol 18 2 k) (keep_old 18 2 k (by decide) hk) (rows[3]?.getD [])
   unfold rowAt
   rw [←E,part3,lookup_map_injective (newCol 18 2) (newCol_injective 18 2)]
   change D6Direct536Data.rowAt 3 k=_
   rw [D6Direct536OriginalDense.rowAt_source 3 k (by decide) hk]
   exact (widened3 k hk).symm
 · rw [←he];exact new3 ⟨k,hk⟩
#print axioms part3
#print axioms new3
#print axioms widened3
#print axioms source3
theorem part4 : (rows[4]?.getD []).filter (fun z=>keepCol 18 2 z.1) =
    (D6Direct536Data.rows[4]?.getD []).map (fun z=>(newCol 18 2 z.1,z.2)) := by
 rw [r4_exact,D6Direct536Data.r4_exact]
 decide +kernel
theorem new4 (j:Fin 3):rowAt 4 (hole 18 2 j.val)=sourceRow 4 (hole 18 2 j.val):=by
 unfold rowAt
 rw [r4_exact]
 revert j;decide +kernel
theorem widened4 (j:Nat)(hj:j<51):sourceRow 4 (newCol 18 2 j)=D6Direct536Source.sourceRow 4 j:=by
 have H:=D6Direct562Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 18 2 j)=D6Direct536Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 18 2 j); let f:=RR1296RawMotherExtract.numerator 2 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source4 (j:Nat)(hj:j<54):rowAt 4 j=sourceRow 4 j:=by
 rcases hole_or_old 18 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 2) (newCol 18 2 k) (keep_old 18 2 k (by decide) hk) (rows[4]?.getD [])
   unfold rowAt
   rw [←E,part4,lookup_map_injective (newCol 18 2) (newCol_injective 18 2)]
   change D6Direct536Data.rowAt 4 k=_
   rw [D6Direct536OriginalDense.rowAt_source 4 k (by decide) hk]
   exact (widened4 k hk).symm
 · rw [←he];exact new4 ⟨k,hk⟩
#print axioms part4
#print axioms new4
#print axioms widened4
#print axioms source4
theorem part5 : (rows[5]?.getD []).filter (fun z=>keepCol 18 2 z.1) =
    (D6Direct536Data.rows[5]?.getD []).map (fun z=>(newCol 18 2 z.1,z.2)) := by
 rw [r5_exact,D6Direct536Data.r5_exact]
 decide +kernel
theorem new5 (j:Fin 3):rowAt 5 (hole 18 2 j.val)=sourceRow 5 (hole 18 2 j.val):=by
 unfold rowAt
 rw [r5_exact]
 revert j;decide +kernel
theorem widened5 (j:Nat)(hj:j<51):sourceRow 5 (newCol 18 2 j)=D6Direct536Source.sourceRow 5 j:=by
 have H:=D6Direct562Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 18 2 j)=D6Direct536Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 18 2 j); let f:=RR1296RawMotherExtract.numerator 2 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source5 (j:Nat)(hj:j<54):rowAt 5 j=sourceRow 5 j:=by
 rcases hole_or_old 18 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 2) (newCol 18 2 k) (keep_old 18 2 k (by decide) hk) (rows[5]?.getD [])
   unfold rowAt
   rw [←E,part5,lookup_map_injective (newCol 18 2) (newCol_injective 18 2)]
   change D6Direct536Data.rowAt 5 k=_
   rw [D6Direct536OriginalDense.rowAt_source 5 k (by decide) hk]
   exact (widened5 k hk).symm
 · rw [←he];exact new5 ⟨k,hk⟩
#print axioms part5
#print axioms new5
#print axioms widened5
#print axioms source5
end D6Direct562SourceRows
