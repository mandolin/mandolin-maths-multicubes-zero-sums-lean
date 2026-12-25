import D6Direct566Source
namespace D6Direct566SourceRows
open D6Direct566Data D6Direct566Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part3 : (rows[3]?.getD []).filter (fun z=>keepCol 19 2 z.1) =
    (D6Direct562Data.rows[3]?.getD []).map (fun z=>(newCol 19 2 z.1,z.2)) := by
 rw [r3_exact,D6Direct562Data.r3_exact]
 decide +kernel
theorem new3 (j:Fin 3):rowAt 3 (hole 19 2 j.val)=sourceRow 3 (hole 19 2 j.val):=by
 unfold rowAt
 rw [r3_exact]
 revert j;decide +kernel
theorem widened3 (j:Nat)(hj:j<54):sourceRow 3 (newCol 19 2 j)=D6Direct562Source.sourceRow 3 j:=by
 have H:=D6Direct566Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 19 2 j)=D6Direct562Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 19 2 j); let f:=RR1296RawMotherExtract.numerator 2 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source3 (j:Nat)(hj:j<57):rowAt 3 j=sourceRow 3 j:=by
 rcases hole_or_old 19 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 2) (newCol 19 2 k) (keep_old 19 2 k (by decide) hk) (rows[3]?.getD [])
   unfold rowAt
   rw [←E,part3,lookup_map_injective (newCol 19 2) (newCol_injective 19 2)]
   change D6Direct562Data.rowAt 3 k=_
   rw [D6Direct562OriginalDense.rowAt_source 3 k (by decide) hk]
   exact (widened3 k hk).symm
 · rw [←he];exact new3 ⟨k,hk⟩
#print axioms part3
#print axioms new3
#print axioms widened3
#print axioms source3
theorem part4 : (rows[4]?.getD []).filter (fun z=>keepCol 19 2 z.1) =
    (D6Direct562Data.rows[4]?.getD []).map (fun z=>(newCol 19 2 z.1,z.2)) := by
 rw [r4_exact,D6Direct562Data.r4_exact]
 decide +kernel
theorem new4 (j:Fin 3):rowAt 4 (hole 19 2 j.val)=sourceRow 4 (hole 19 2 j.val):=by
 unfold rowAt
 rw [r4_exact]
 revert j;decide +kernel
theorem widened4 (j:Nat)(hj:j<54):sourceRow 4 (newCol 19 2 j)=D6Direct562Source.sourceRow 4 j:=by
 have H:=D6Direct566Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 19 2 j)=D6Direct562Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 19 2 j); let f:=RR1296RawMotherExtract.numerator 2 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source4 (j:Nat)(hj:j<57):rowAt 4 j=sourceRow 4 j:=by
 rcases hole_or_old 19 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 2) (newCol 19 2 k) (keep_old 19 2 k (by decide) hk) (rows[4]?.getD [])
   unfold rowAt
   rw [←E,part4,lookup_map_injective (newCol 19 2) (newCol_injective 19 2)]
   change D6Direct562Data.rowAt 4 k=_
   rw [D6Direct562OriginalDense.rowAt_source 4 k (by decide) hk]
   exact (widened4 k hk).symm
 · rw [←he];exact new4 ⟨k,hk⟩
#print axioms part4
#print axioms new4
#print axioms widened4
#print axioms source4
theorem part5 : (rows[5]?.getD []).filter (fun z=>keepCol 19 2 z.1) =
    (D6Direct562Data.rows[5]?.getD []).map (fun z=>(newCol 19 2 z.1,z.2)) := by
 rw [r5_exact,D6Direct562Data.r5_exact]
 decide +kernel
theorem new5 (j:Fin 3):rowAt 5 (hole 19 2 j.val)=sourceRow 5 (hole 19 2 j.val):=by
 unfold rowAt
 rw [r5_exact]
 revert j;decide +kernel
theorem widened5 (j:Nat)(hj:j<54):sourceRow 5 (newCol 19 2 j)=D6Direct562Source.sourceRow 5 j:=by
 have H:=D6Direct566Source.fast_widen 2 j hj
 change fastColumn 2 (newCol 19 2 j)=D6Direct562Source.fastColumn 2 j at H
 change (let c:=fastColumn 2 (newCol 19 2 j); let f:=RR1296RawMotherExtract.numerator 2 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 2 j;let f:=RR1296RawMotherExtract.numerator 2 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source5 (j:Nat)(hj:j<57):rowAt 5 j=sourceRow 5 j:=by
 rcases hole_or_old 19 2 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 2) (newCol 19 2 k) (keep_old 19 2 k (by decide) hk) (rows[5]?.getD [])
   unfold rowAt
   rw [←E,part5,lookup_map_injective (newCol 19 2) (newCol_injective 19 2)]
   change D6Direct562Data.rowAt 5 k=_
   rw [D6Direct562OriginalDense.rowAt_source 5 k (by decide) hk]
   exact (widened5 k hk).symm
 · rw [←he];exact new5 ⟨k,hk⟩
#print axioms part5
#print axioms new5
#print axioms widened5
#print axioms source5
end D6Direct566SourceRows
