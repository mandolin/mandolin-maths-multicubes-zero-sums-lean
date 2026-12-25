import D6Direct566Source
namespace D6Direct566SourceRows
open D6Direct566Data D6Direct566Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part9 : (rows[9]?.getD []).filter (fun z=>keepCol 19 4 z.1) =
    (D6Direct562Data.rows[9]?.getD []).map (fun z=>(newCol 19 4 z.1,z.2)) := by
 rw [r9_exact,D6Direct562Data.r9_exact]
 decide +kernel
theorem new9 (j:Fin 3):rowAt 9 (hole 19 4 j.val)=sourceRow 9 (hole 19 4 j.val):=by
 unfold rowAt
 rw [r9_exact]
 revert j;decide +kernel
theorem widened9 (j:Nat)(hj:j<54):sourceRow 9 (newCol 19 4 j)=D6Direct562Source.sourceRow 9 j:=by
 have H:=D6Direct566Source.fast_widen 4 j hj
 change fastColumn 4 (newCol 19 4 j)=D6Direct562Source.fastColumn 4 j at H
 change (let c:=fastColumn 4 (newCol 19 4 j); let f:=RR1296RawMotherExtract.numerator 4 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 4 j;let f:=RR1296RawMotherExtract.numerator 4 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source9 (j:Nat)(hj:j<57):rowAt 9 j=sourceRow 9 j:=by
 rcases hole_or_old 19 4 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 4) (newCol 19 4 k) (keep_old 19 4 k (by decide) hk) (rows[9]?.getD [])
   unfold rowAt
   rw [←E,part9,lookup_map_injective (newCol 19 4) (newCol_injective 19 4)]
   change D6Direct562Data.rowAt 9 k=_
   rw [D6Direct562OriginalDense.rowAt_source 9 k (by decide) hk]
   exact (widened9 k hk).symm
 · rw [←he];exact new9 ⟨k,hk⟩
#print axioms part9
#print axioms new9
#print axioms widened9
#print axioms source9
theorem part10 : (rows[10]?.getD []).filter (fun z=>keepCol 19 4 z.1) =
    (D6Direct563Data.rows[10]?.getD []).map (fun z=>(newCol 19 4 z.1,z.2)) := by
 rw [r10_exact,D6Direct563Data.r10_exact]
 decide +kernel
theorem new10 (j:Fin 3):rowAt 10 (hole 19 4 j.val)=sourceRow 10 (hole 19 4 j.val):=by
 unfold rowAt
 rw [r10_exact]
 revert j;decide +kernel
theorem widened10 (j:Nat)(hj:j<54):sourceRow 10 (newCol 19 4 j)=D6Direct563Source.sourceRow 10 j:=by
 have H:=D6Direct566Source.fast_widen 4 j hj
 change fastColumn 4 (newCol 19 4 j)=D6Direct563Source.fastColumn 4 j at H
 change (let c:=fastColumn 4 (newCol 19 4 j); let f:=RR1296RawMotherExtract.numerator 4 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct563Source.fastColumn 4 j;let f:=RR1296RawMotherExtract.numerator 4 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source10 (j:Nat)(hj:j<57):rowAt 10 j=sourceRow 10 j:=by
 rcases hole_or_old 19 4 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 4) (newCol 19 4 k) (keep_old 19 4 k (by decide) hk) (rows[10]?.getD [])
   unfold rowAt
   rw [←E,part10,lookup_map_injective (newCol 19 4) (newCol_injective 19 4)]
   change D6Direct563Data.rowAt 10 k=_
   rw [D6Direct563SourceAll.rowAt_source 10 k (by decide) hk]
   exact (widened10 k hk).symm
 · rw [←he];exact new10 ⟨k,hk⟩
#print axioms part10
#print axioms new10
#print axioms widened10
#print axioms source10
theorem part11 : (rows[11]?.getD []).filter (fun z=>keepCol 19 5 z.1) =
    (D6Direct562Data.rows[10]?.getD []).map (fun z=>(newCol 19 5 z.1,z.2)) := by
 rw [r11_exact,D6Direct562Data.r10_exact]
 decide +kernel
theorem new11 (j:Fin 3):rowAt 11 (hole 19 5 j.val)=sourceRow 11 (hole 19 5 j.val):=by
 unfold rowAt
 rw [r11_exact]
 revert j;decide +kernel
theorem widened11 (j:Nat)(hj:j<54):sourceRow 11 (newCol 19 5 j)=D6Direct562Source.sourceRow 10 j:=by
 have H:=D6Direct566Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 19 5 j)=D6Direct562Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 19 5 j); let f:=RR1296RawMotherExtract.numerator 5 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source11 (j:Nat)(hj:j<57):rowAt 11 j=sourceRow 11 j:=by
 rcases hole_or_old 19 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 5) (newCol 19 5 k) (keep_old 19 5 k (by decide) hk) (rows[11]?.getD [])
   unfold rowAt
   rw [←E,part11,lookup_map_injective (newCol 19 5) (newCol_injective 19 5)]
   change D6Direct562Data.rowAt 10 k=_
   rw [D6Direct562OriginalDense.rowAt_source 10 k (by decide) hk]
   exact (widened11 k hk).symm
 · rw [←he];exact new11 ⟨k,hk⟩
#print axioms part11
#print axioms new11
#print axioms widened11
#print axioms source11
end D6Direct566SourceRows
