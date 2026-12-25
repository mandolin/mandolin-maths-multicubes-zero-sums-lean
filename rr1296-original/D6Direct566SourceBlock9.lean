import D6Direct566Source
namespace D6Direct566SourceRows
open D6Direct566Data D6Direct566Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part27 : (rows[27]?.getD []).filter (fun z=>keepCol 19 7 z.1) =
    (D6Direct562Data.rows[24]?.getD []).map (fun z=>(newCol 19 7 z.1,z.2)) := by
 rw [r27_exact,D6Direct562Data.r24_exact]
 decide +kernel
theorem new27 (j:Fin 3):rowAt 27 (hole 19 7 j.val)=sourceRow 27 (hole 19 7 j.val):=by
 unfold rowAt
 rw [r27_exact]
 revert j;decide +kernel
theorem widened27 (j:Nat)(hj:j<54):sourceRow 27 (newCol 19 7 j)=D6Direct562Source.sourceRow 24 j:=by
 have H:=D6Direct566Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 19 7 j)=D6Direct562Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 19 7 j); let f:=RR1296RawMotherExtract.numerator 7 4 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 4 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source27 (j:Nat)(hj:j<57):rowAt 27 j=sourceRow 27 j:=by
 rcases hole_or_old 19 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 7) (newCol 19 7 k) (keep_old 19 7 k (by decide) hk) (rows[27]?.getD [])
   unfold rowAt
   rw [←E,part27,lookup_map_injective (newCol 19 7) (newCol_injective 19 7)]
   change D6Direct562Data.rowAt 24 k=_
   rw [D6Direct562OriginalDense.rowAt_source 24 k (by decide) hk]
   exact (widened27 k hk).symm
 · rw [←he];exact new27 ⟨k,hk⟩
#print axioms part27
#print axioms new27
#print axioms widened27
#print axioms source27
theorem part28 : (rows[28]?.getD []).filter (fun z=>keepCol 19 7 z.1) =
    (D6Direct562Data.rows[25]?.getD []).map (fun z=>(newCol 19 7 z.1,z.2)) := by
 rw [r28_exact,D6Direct562Data.r25_exact]
 decide +kernel
theorem new28 (j:Fin 3):rowAt 28 (hole 19 7 j.val)=sourceRow 28 (hole 19 7 j.val):=by
 unfold rowAt
 rw [r28_exact]
 revert j;decide +kernel
theorem widened28 (j:Nat)(hj:j<54):sourceRow 28 (newCol 19 7 j)=D6Direct562Source.sourceRow 25 j:=by
 have H:=D6Direct566Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 19 7 j)=D6Direct562Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 19 7 j); let f:=RR1296RawMotherExtract.numerator 7 5 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 5 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source28 (j:Nat)(hj:j<57):rowAt 28 j=sourceRow 28 j:=by
 rcases hole_or_old 19 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 7) (newCol 19 7 k) (keep_old 19 7 k (by decide) hk) (rows[28]?.getD [])
   unfold rowAt
   rw [←E,part28,lookup_map_injective (newCol 19 7) (newCol_injective 19 7)]
   change D6Direct562Data.rowAt 25 k=_
   rw [D6Direct562OriginalDense.rowAt_source 25 k (by decide) hk]
   exact (widened28 k hk).symm
 · rw [←he];exact new28 ⟨k,hk⟩
#print axioms part28
#print axioms new28
#print axioms widened28
#print axioms source28
theorem part29 : (rows[29]?.getD []).filter (fun z=>keepCol 19 7 z.1) =
    (D6Direct562Data.rows[26]?.getD []).map (fun z=>(newCol 19 7 z.1,z.2)) := by
 rw [r29_exact,D6Direct562Data.r26_exact]
 decide +kernel
theorem new29 (j:Fin 3):rowAt 29 (hole 19 7 j.val)=sourceRow 29 (hole 19 7 j.val):=by
 unfold rowAt
 rw [r29_exact]
 revert j;decide +kernel
theorem widened29 (j:Nat)(hj:j<54):sourceRow 29 (newCol 19 7 j)=D6Direct562Source.sourceRow 26 j:=by
 have H:=D6Direct566Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 19 7 j)=D6Direct562Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 19 7 j); let f:=RR1296RawMotherExtract.numerator 7 6 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 6 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source29 (j:Nat)(hj:j<57):rowAt 29 j=sourceRow 29 j:=by
 rcases hole_or_old 19 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 7) (newCol 19 7 k) (keep_old 19 7 k (by decide) hk) (rows[29]?.getD [])
   unfold rowAt
   rw [←E,part29,lookup_map_injective (newCol 19 7) (newCol_injective 19 7)]
   change D6Direct562Data.rowAt 26 k=_
   rw [D6Direct562OriginalDense.rowAt_source 26 k (by decide) hk]
   exact (widened29 k hk).symm
 · rw [←he];exact new29 ⟨k,hk⟩
#print axioms part29
#print axioms new29
#print axioms widened29
#print axioms source29
end D6Direct566SourceRows
