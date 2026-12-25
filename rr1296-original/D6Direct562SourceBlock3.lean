import D6Direct562Source
namespace D6Direct562SourceRows
open D6Direct562Data D6Direct562Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part9 : (rows[9]?.getD []).filter (fun z=>keepCol 18 4 z.1) =
    (D6Direct536Data.rows[9]?.getD []).map (fun z=>(newCol 18 4 z.1,z.2)) := by
 rw [r9_exact,D6Direct536Data.r9_exact]
 decide +kernel
theorem new9 (j:Fin 3):rowAt 9 (hole 18 4 j.val)=sourceRow 9 (hole 18 4 j.val):=by
 unfold rowAt
 rw [r9_exact]
 revert j;decide +kernel
theorem widened9 (j:Nat)(hj:j<51):sourceRow 9 (newCol 18 4 j)=D6Direct536Source.sourceRow 9 j:=by
 have H:=D6Direct562Source.fast_widen 4 j hj
 change fastColumn 4 (newCol 18 4 j)=D6Direct536Source.fastColumn 4 j at H
 change (let c:=fastColumn 4 (newCol 18 4 j); let f:=RR1296RawMotherExtract.numerator 4 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 4 j;let f:=RR1296RawMotherExtract.numerator 4 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source9 (j:Nat)(hj:j<54):rowAt 9 j=sourceRow 9 j:=by
 rcases hole_or_old 18 4 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 4) (newCol 18 4 k) (keep_old 18 4 k (by decide) hk) (rows[9]?.getD [])
   unfold rowAt
   rw [←E,part9,lookup_map_injective (newCol 18 4) (newCol_injective 18 4)]
   change D6Direct536Data.rowAt 9 k=_
   rw [D6Direct536OriginalDense.rowAt_source 9 k (by decide) hk]
   exact (widened9 k hk).symm
 · rw [←he];exact new9 ⟨k,hk⟩
#print axioms part9
#print axioms new9
#print axioms widened9
#print axioms source9
theorem part10 : (rows[10]?.getD []).filter (fun z=>keepCol 18 5 z.1) =
    (D6Direct536Data.rows[11]?.getD []).map (fun z=>(newCol 18 5 z.1,z.2)) := by
 rw [r10_exact,D6Direct536Data.r11_exact]
 decide +kernel
theorem new10 (j:Fin 3):rowAt 10 (hole 18 5 j.val)=sourceRow 10 (hole 18 5 j.val):=by
 unfold rowAt
 rw [r10_exact]
 revert j;decide +kernel
theorem widened10 (j:Nat)(hj:j<51):sourceRow 10 (newCol 18 5 j)=D6Direct536Source.sourceRow 11 j:=by
 have H:=D6Direct562Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 18 5 j)=D6Direct536Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 18 5 j); let f:=RR1296RawMotherExtract.numerator 5 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source10 (j:Nat)(hj:j<54):rowAt 10 j=sourceRow 10 j:=by
 rcases hole_or_old 18 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 5) (newCol 18 5 k) (keep_old 18 5 k (by decide) hk) (rows[10]?.getD [])
   unfold rowAt
   rw [←E,part10,lookup_map_injective (newCol 18 5) (newCol_injective 18 5)]
   change D6Direct536Data.rowAt 11 k=_
   rw [D6Direct536OriginalDense.rowAt_source 11 k (by decide) hk]
   exact (widened10 k hk).symm
 · rw [←he];exact new10 ⟨k,hk⟩
#print axioms part10
#print axioms new10
#print axioms widened10
#print axioms source10
theorem part11 : (rows[11]?.getD []).filter (fun z=>keepCol 18 5 z.1) =
    (D6Direct536Data.rows[12]?.getD []).map (fun z=>(newCol 18 5 z.1,z.2)) := by
 rw [r11_exact,D6Direct536Data.r12_exact]
 decide +kernel
theorem new11 (j:Fin 3):rowAt 11 (hole 18 5 j.val)=sourceRow 11 (hole 18 5 j.val):=by
 unfold rowAt
 rw [r11_exact]
 revert j;decide +kernel
theorem widened11 (j:Nat)(hj:j<51):sourceRow 11 (newCol 18 5 j)=D6Direct536Source.sourceRow 12 j:=by
 have H:=D6Direct562Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 18 5 j)=D6Direct536Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 18 5 j); let f:=RR1296RawMotherExtract.numerator 5 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct536Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source11 (j:Nat)(hj:j<54):rowAt 11 j=sourceRow 11 j:=by
 rcases hole_or_old 18 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 18 5) (newCol 18 5 k) (keep_old 18 5 k (by decide) hk) (rows[11]?.getD [])
   unfold rowAt
   rw [←E,part11,lookup_map_injective (newCol 18 5) (newCol_injective 18 5)]
   change D6Direct536Data.rowAt 12 k=_
   rw [D6Direct536OriginalDense.rowAt_source 12 k (by decide) hk]
   exact (widened11 k hk).symm
 · rw [←he];exact new11 ⟨k,hk⟩
#print axioms part11
#print axioms new11
#print axioms widened11
#print axioms source11
end D6Direct562SourceRows
