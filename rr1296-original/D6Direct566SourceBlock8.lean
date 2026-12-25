import D6Direct566Source
namespace D6Direct566SourceRows
open D6Direct566Data D6Direct566Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part24 : (rows[24]?.getD []).filter (fun z=>keepCol 19 7 z.1) =
    (D6Direct562Data.rows[21]?.getD []).map (fun z=>(newCol 19 7 z.1,z.2)) := by
 rw [r24_exact,D6Direct562Data.r21_exact]
 decide +kernel
theorem new24 (j:Fin 3):rowAt 24 (hole 19 7 j.val)=sourceRow 24 (hole 19 7 j.val):=by
 unfold rowAt
 rw [r24_exact]
 revert j;decide +kernel
theorem widened24 (j:Nat)(hj:j<54):sourceRow 24 (newCol 19 7 j)=D6Direct562Source.sourceRow 21 j:=by
 have H:=D6Direct566Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 19 7 j)=D6Direct562Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 19 7 j); let f:=RR1296RawMotherExtract.numerator 7 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source24 (j:Nat)(hj:j<57):rowAt 24 j=sourceRow 24 j:=by
 rcases hole_or_old 19 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 7) (newCol 19 7 k) (keep_old 19 7 k (by decide) hk) (rows[24]?.getD [])
   unfold rowAt
   rw [←E,part24,lookup_map_injective (newCol 19 7) (newCol_injective 19 7)]
   change D6Direct562Data.rowAt 21 k=_
   rw [D6Direct562OriginalDense.rowAt_source 21 k (by decide) hk]
   exact (widened24 k hk).symm
 · rw [←he];exact new24 ⟨k,hk⟩
#print axioms part24
#print axioms new24
#print axioms widened24
#print axioms source24
theorem part25 : (rows[25]?.getD []).filter (fun z=>keepCol 19 7 z.1) =
    (D6Direct562Data.rows[22]?.getD []).map (fun z=>(newCol 19 7 z.1,z.2)) := by
 rw [r25_exact,D6Direct562Data.r22_exact]
 decide +kernel
theorem new25 (j:Fin 3):rowAt 25 (hole 19 7 j.val)=sourceRow 25 (hole 19 7 j.val):=by
 unfold rowAt
 rw [r25_exact]
 revert j;decide +kernel
theorem widened25 (j:Nat)(hj:j<54):sourceRow 25 (newCol 19 7 j)=D6Direct562Source.sourceRow 22 j:=by
 have H:=D6Direct566Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 19 7 j)=D6Direct562Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 19 7 j); let f:=RR1296RawMotherExtract.numerator 7 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 2 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source25 (j:Nat)(hj:j<57):rowAt 25 j=sourceRow 25 j:=by
 rcases hole_or_old 19 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 7) (newCol 19 7 k) (keep_old 19 7 k (by decide) hk) (rows[25]?.getD [])
   unfold rowAt
   rw [←E,part25,lookup_map_injective (newCol 19 7) (newCol_injective 19 7)]
   change D6Direct562Data.rowAt 22 k=_
   rw [D6Direct562OriginalDense.rowAt_source 22 k (by decide) hk]
   exact (widened25 k hk).symm
 · rw [←he];exact new25 ⟨k,hk⟩
#print axioms part25
#print axioms new25
#print axioms widened25
#print axioms source25
theorem part26 : (rows[26]?.getD []).filter (fun z=>keepCol 19 7 z.1) =
    (D6Direct562Data.rows[23]?.getD []).map (fun z=>(newCol 19 7 z.1,z.2)) := by
 rw [r26_exact,D6Direct562Data.r23_exact]
 decide +kernel
theorem new26 (j:Fin 3):rowAt 26 (hole 19 7 j.val)=sourceRow 26 (hole 19 7 j.val):=by
 unfold rowAt
 rw [r26_exact]
 revert j;decide +kernel
theorem widened26 (j:Nat)(hj:j<54):sourceRow 26 (newCol 19 7 j)=D6Direct562Source.sourceRow 23 j:=by
 have H:=D6Direct566Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 19 7 j)=D6Direct562Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 19 7 j); let f:=RR1296RawMotherExtract.numerator 7 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source26 (j:Nat)(hj:j<57):rowAt 26 j=sourceRow 26 j:=by
 rcases hole_or_old 19 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 7) (newCol 19 7 k) (keep_old 19 7 k (by decide) hk) (rows[26]?.getD [])
   unfold rowAt
   rw [←E,part26,lookup_map_injective (newCol 19 7) (newCol_injective 19 7)]
   change D6Direct562Data.rowAt 23 k=_
   rw [D6Direct562OriginalDense.rowAt_source 23 k (by decide) hk]
   exact (widened26 k hk).symm
 · rw [←he];exact new26 ⟨k,hk⟩
#print axioms part26
#print axioms new26
#print axioms widened26
#print axioms source26
end D6Direct566SourceRows
