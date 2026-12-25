import D6Direct566Source
namespace D6Direct566SourceRows
open D6Direct566Data D6Direct566Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part21 : (rows[21]?.getD []).filter (fun z=>keepCol 19 6 z.1) =
    (D6Direct562Data.rows[18]?.getD []).map (fun z=>(newCol 19 6 z.1,z.2)) := by
 rw [r21_exact,D6Direct562Data.r18_exact]
 decide +kernel
theorem new21 (j:Fin 3):rowAt 21 (hole 19 6 j.val)=sourceRow 21 (hole 19 6 j.val):=by
 unfold rowAt
 rw [r21_exact]
 revert j;decide +kernel
theorem widened21 (j:Nat)(hj:j<54):sourceRow 21 (newCol 19 6 j)=D6Direct562Source.sourceRow 18 j:=by
 have H:=D6Direct566Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 19 6 j)=D6Direct562Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 19 6 j); let f:=RR1296RawMotherExtract.numerator 6 6 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 6 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source21 (j:Nat)(hj:j<57):rowAt 21 j=sourceRow 21 j:=by
 rcases hole_or_old 19 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 6) (newCol 19 6 k) (keep_old 19 6 k (by decide) hk) (rows[21]?.getD [])
   unfold rowAt
   rw [←E,part21,lookup_map_injective (newCol 19 6) (newCol_injective 19 6)]
   change D6Direct562Data.rowAt 18 k=_
   rw [D6Direct562OriginalDense.rowAt_source 18 k (by decide) hk]
   exact (widened21 k hk).symm
 · rw [←he];exact new21 ⟨k,hk⟩
#print axioms part21
#print axioms new21
#print axioms widened21
#print axioms source21
theorem part22 : (rows[22]?.getD []).filter (fun z=>keepCol 19 6 z.1) =
    (D6Direct562Data.rows[19]?.getD []).map (fun z=>(newCol 19 6 z.1,z.2)) := by
 rw [r22_exact,D6Direct562Data.r19_exact]
 decide +kernel
theorem new22 (j:Fin 3):rowAt 22 (hole 19 6 j.val)=sourceRow 22 (hole 19 6 j.val):=by
 unfold rowAt
 rw [r22_exact]
 revert j;decide +kernel
theorem widened22 (j:Nat)(hj:j<54):sourceRow 22 (newCol 19 6 j)=D6Direct562Source.sourceRow 19 j:=by
 have H:=D6Direct566Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 19 6 j)=D6Direct562Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 19 6 j); let f:=RR1296RawMotherExtract.numerator 6 7 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 7 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source22 (j:Nat)(hj:j<57):rowAt 22 j=sourceRow 22 j:=by
 rcases hole_or_old 19 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 6) (newCol 19 6 k) (keep_old 19 6 k (by decide) hk) (rows[22]?.getD [])
   unfold rowAt
   rw [←E,part22,lookup_map_injective (newCol 19 6) (newCol_injective 19 6)]
   change D6Direct562Data.rowAt 19 k=_
   rw [D6Direct562OriginalDense.rowAt_source 19 k (by decide) hk]
   exact (widened22 k hk).symm
 · rw [←he];exact new22 ⟨k,hk⟩
#print axioms part22
#print axioms new22
#print axioms widened22
#print axioms source22
theorem part23 : (rows[23]?.getD []).filter (fun z=>keepCol 19 7 z.1) =
    (D6Direct562Data.rows[20]?.getD []).map (fun z=>(newCol 19 7 z.1,z.2)) := by
 rw [r23_exact,D6Direct562Data.r20_exact]
 decide +kernel
theorem new23 (j:Fin 3):rowAt 23 (hole 19 7 j.val)=sourceRow 23 (hole 19 7 j.val):=by
 unfold rowAt
 rw [r23_exact]
 revert j;decide +kernel
theorem widened23 (j:Nat)(hj:j<54):sourceRow 23 (newCol 19 7 j)=D6Direct562Source.sourceRow 20 j:=by
 have H:=D6Direct566Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 19 7 j)=D6Direct562Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 19 7 j); let f:=RR1296RawMotherExtract.numerator 7 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source23 (j:Nat)(hj:j<57):rowAt 23 j=sourceRow 23 j:=by
 rcases hole_or_old 19 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 7) (newCol 19 7 k) (keep_old 19 7 k (by decide) hk) (rows[23]?.getD [])
   unfold rowAt
   rw [←E,part23,lookup_map_injective (newCol 19 7) (newCol_injective 19 7)]
   change D6Direct562Data.rowAt 20 k=_
   rw [D6Direct562OriginalDense.rowAt_source 20 k (by decide) hk]
   exact (widened23 k hk).symm
 · rw [←he];exact new23 ⟨k,hk⟩
#print axioms part23
#print axioms new23
#print axioms widened23
#print axioms source23
end D6Direct566SourceRows
