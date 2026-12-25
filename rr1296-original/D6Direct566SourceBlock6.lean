import D6Direct566Source
namespace D6Direct566SourceRows
open D6Direct566Data D6Direct566Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part18 : (rows[18]?.getD []).filter (fun z=>keepCol 19 6 z.1) =
    (D6Direct562Data.rows[15]?.getD []).map (fun z=>(newCol 19 6 z.1,z.2)) := by
 rw [r18_exact,D6Direct562Data.r15_exact]
 decide +kernel
theorem new18 (j:Fin 3):rowAt 18 (hole 19 6 j.val)=sourceRow 18 (hole 19 6 j.val):=by
 unfold rowAt
 rw [r18_exact]
 revert j;decide +kernel
theorem widened18 (j:Nat)(hj:j<54):sourceRow 18 (newCol 19 6 j)=D6Direct562Source.sourceRow 15 j:=by
 have H:=D6Direct566Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 19 6 j)=D6Direct562Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 19 6 j); let f:=RR1296RawMotherExtract.numerator 6 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 3 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source18 (j:Nat)(hj:j<57):rowAt 18 j=sourceRow 18 j:=by
 rcases hole_or_old 19 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 6) (newCol 19 6 k) (keep_old 19 6 k (by decide) hk) (rows[18]?.getD [])
   unfold rowAt
   rw [←E,part18,lookup_map_injective (newCol 19 6) (newCol_injective 19 6)]
   change D6Direct562Data.rowAt 15 k=_
   rw [D6Direct562OriginalDense.rowAt_source 15 k (by decide) hk]
   exact (widened18 k hk).symm
 · rw [←he];exact new18 ⟨k,hk⟩
#print axioms part18
#print axioms new18
#print axioms widened18
#print axioms source18
theorem part19 : (rows[19]?.getD []).filter (fun z=>keepCol 19 6 z.1) =
    (D6Direct562Data.rows[16]?.getD []).map (fun z=>(newCol 19 6 z.1,z.2)) := by
 rw [r19_exact,D6Direct562Data.r16_exact]
 decide +kernel
theorem new19 (j:Fin 3):rowAt 19 (hole 19 6 j.val)=sourceRow 19 (hole 19 6 j.val):=by
 unfold rowAt
 rw [r19_exact]
 revert j;decide +kernel
theorem widened19 (j:Nat)(hj:j<54):sourceRow 19 (newCol 19 6 j)=D6Direct562Source.sourceRow 16 j:=by
 have H:=D6Direct566Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 19 6 j)=D6Direct562Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 19 6 j); let f:=RR1296RawMotherExtract.numerator 6 4 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 4 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source19 (j:Nat)(hj:j<57):rowAt 19 j=sourceRow 19 j:=by
 rcases hole_or_old 19 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 6) (newCol 19 6 k) (keep_old 19 6 k (by decide) hk) (rows[19]?.getD [])
   unfold rowAt
   rw [←E,part19,lookup_map_injective (newCol 19 6) (newCol_injective 19 6)]
   change D6Direct562Data.rowAt 16 k=_
   rw [D6Direct562OriginalDense.rowAt_source 16 k (by decide) hk]
   exact (widened19 k hk).symm
 · rw [←he];exact new19 ⟨k,hk⟩
#print axioms part19
#print axioms new19
#print axioms widened19
#print axioms source19
theorem part20 : (rows[20]?.getD []).filter (fun z=>keepCol 19 6 z.1) =
    (D6Direct562Data.rows[17]?.getD []).map (fun z=>(newCol 19 6 z.1,z.2)) := by
 rw [r20_exact,D6Direct562Data.r17_exact]
 decide +kernel
theorem new20 (j:Fin 3):rowAt 20 (hole 19 6 j.val)=sourceRow 20 (hole 19 6 j.val):=by
 unfold rowAt
 rw [r20_exact]
 revert j;decide +kernel
theorem widened20 (j:Nat)(hj:j<54):sourceRow 20 (newCol 19 6 j)=D6Direct562Source.sourceRow 17 j:=by
 have H:=D6Direct566Source.fast_widen 6 j hj
 change fastColumn 6 (newCol 19 6 j)=D6Direct562Source.fastColumn 6 j at H
 change (let c:=fastColumn 6 (newCol 19 6 j); let f:=RR1296RawMotherExtract.numerator 6 5 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 6 j;let f:=RR1296RawMotherExtract.numerator 6 5 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source20 (j:Nat)(hj:j<57):rowAt 20 j=sourceRow 20 j:=by
 rcases hole_or_old 19 6 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 6) (newCol 19 6 k) (keep_old 19 6 k (by decide) hk) (rows[20]?.getD [])
   unfold rowAt
   rw [←E,part20,lookup_map_injective (newCol 19 6) (newCol_injective 19 6)]
   change D6Direct562Data.rowAt 17 k=_
   rw [D6Direct562OriginalDense.rowAt_source 17 k (by decide) hk]
   exact (widened20 k hk).symm
 · rw [←he];exact new20 ⟨k,hk⟩
#print axioms part20
#print axioms new20
#print axioms widened20
#print axioms source20
end D6Direct566SourceRows
