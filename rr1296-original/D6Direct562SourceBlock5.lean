import D6Direct562Source
namespace D6Direct562SourceRows
open D6Direct562Data D6Direct562Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part15 : (rows[15]?.getD []).filter (fun z=>keepCol 18 6 z.1) =
    (D6Direct536Data.rows[16]?.getD []).map (fun z=>(newCol 18 6 z.1,z.2)) := by
 rw [r15_exact,D6Direct536Data.r16_exact]
 decide +kernel
theorem new15 (j:Fin 3):rowAt 15 (hole 18 6 j.val)=sourceRow 15 (hole 18 6 j.val):=by
 unfold rowAt
 rw [r15_exact]
 revert j;decide +kernel
theorem widened15 (j:Nat)(hj:j<51):sourceRow 15 (newCol 18 6 j)=D6Direct536Source.sourceRow 16 j:=by
 have H:=D6Direct562Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 18 6 j)=D6Direct536Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 18 6 j); let f:=RR1296RawMotherExtract.numerator 6 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source15 (j:Nat)(hj:j<54):rowAt 15 j=sourceRow 15 j:=by
 rcases hole_or_old 18 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 6) (newCol 18 6 k) (keep_old 18 6 k (by decide) hk) (rows[15]?.getD [])
   unfold rowAt
   rw [←E,part15,lookup_map_injective (newCol 18 6) (newCol_injective 18 6)]
   change D6Direct536Data.rowAt 16 k=_
   rw [D6Direct536OriginalDense.rowAt_source 16 k (by decide) hk]
   exact (widened15 k hk).symm
 · rw [←he];exact new15 ⟨k,hk⟩
#print axioms part15
#print axioms new15
#print axioms widened15
#print axioms source15
theorem part16 : (rows[16]?.getD []).filter (fun z=>keepCol 18 6 z.1) =
    (D6Direct536Data.rows[17]?.getD []).map (fun z=>(newCol 18 6 z.1,z.2)) := by
 rw [r16_exact,D6Direct536Data.r17_exact]
 decide +kernel
theorem new16 (j:Fin 3):rowAt 16 (hole 18 6 j.val)=sourceRow 16 (hole 18 6 j.val):=by
 unfold rowAt
 rw [r16_exact]
 revert j;decide +kernel
theorem widened16 (j:Nat)(hj:j<51):sourceRow 16 (newCol 18 6 j)=D6Direct536Source.sourceRow 17 j:=by
 have H:=D6Direct562Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 18 6 j)=D6Direct536Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 18 6 j); let f:=RR1296RawMotherExtract.numerator 6 4 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 4 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source16 (j:Nat)(hj:j<54):rowAt 16 j=sourceRow 16 j:=by
 rcases hole_or_old 18 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 6) (newCol 18 6 k) (keep_old 18 6 k (by decide) hk) (rows[16]?.getD [])
   unfold rowAt
   rw [←E,part16,lookup_map_injective (newCol 18 6) (newCol_injective 18 6)]
   change D6Direct536Data.rowAt 17 k=_
   rw [D6Direct536OriginalDense.rowAt_source 17 k (by decide) hk]
   exact (widened16 k hk).symm
 · rw [←he];exact new16 ⟨k,hk⟩
#print axioms part16
#print axioms new16
#print axioms widened16
#print axioms source16
theorem part17 : (rows[17]?.getD []).filter (fun z=>keepCol 18 6 z.1) =
    (D6Direct536Data.rows[18]?.getD []).map (fun z=>(newCol 18 6 z.1,z.2)) := by
 rw [r17_exact,D6Direct536Data.r18_exact]
 decide +kernel
theorem new17 (j:Fin 3):rowAt 17 (hole 18 6 j.val)=sourceRow 17 (hole 18 6 j.val):=by
 unfold rowAt
 rw [r17_exact]
 revert j;decide +kernel
theorem widened17 (j:Nat)(hj:j<51):sourceRow 17 (newCol 18 6 j)=D6Direct536Source.sourceRow 18 j:=by
 have H:=D6Direct562Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 18 6 j)=D6Direct536Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 18 6 j); let f:=RR1296RawMotherExtract.numerator 6 5 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 5 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source17 (j:Nat)(hj:j<54):rowAt 17 j=sourceRow 17 j:=by
 rcases hole_or_old 18 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 6) (newCol 18 6 k) (keep_old 18 6 k (by decide) hk) (rows[17]?.getD [])
   unfold rowAt
   rw [←E,part17,lookup_map_injective (newCol 18 6) (newCol_injective 18 6)]
   change D6Direct536Data.rowAt 18 k=_
   rw [D6Direct536OriginalDense.rowAt_source 18 k (by decide) hk]
   exact (widened17 k hk).symm
 · rw [←he];exact new17 ⟨k,hk⟩
#print axioms part17
#print axioms new17
#print axioms widened17
#print axioms source17
end D6Direct562SourceRows
