import D6Direct566Source
namespace D6Direct566SourceRows
open D6Direct566Data D6Direct566Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part30 : (rows[30]?.getD []).filter (fun z=>keepCol 19 7 z.1) =
    (D6Direct562Data.rows[27]?.getD []).map (fun z=>(newCol 19 7 z.1,z.2)) := by
 rw [r30_exact,D6Direct562Data.r27_exact]
 decide +kernel
theorem new30 (j:Fin 3):rowAt 30 (hole 19 7 j.val)=sourceRow 30 (hole 19 7 j.val):=by
 unfold rowAt
 rw [r30_exact]
 revert j;decide +kernel
theorem widened30 (j:Nat)(hj:j<54):sourceRow 30 (newCol 19 7 j)=D6Direct562Source.sourceRow 27 j:=by
 have H:=D6Direct566Source.fast_widen 7 j hj
 change fastColumn 7 (newCol 19 7 j)=D6Direct562Source.fastColumn 7 j at H
 change (let c:=fastColumn 7 (newCol 19 7 j); let f:=RR1296RawMotherExtract.numerator 7 7 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 7 j;let f:=RR1296RawMotherExtract.numerator 7 7 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source30 (j:Nat)(hj:j<57):rowAt 30 j=sourceRow 30 j:=by
 rcases hole_or_old 19 7 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 7) (newCol 19 7 k) (keep_old 19 7 k (by decide) hk) (rows[30]?.getD [])
   unfold rowAt
   rw [←E,part30,lookup_map_injective (newCol 19 7) (newCol_injective 19 7)]
   change D6Direct562Data.rowAt 27 k=_
   rw [D6Direct562OriginalDense.rowAt_source 27 k (by decide) hk]
   exact (widened30 k hk).symm
 · rw [←he];exact new30 ⟨k,hk⟩
#print axioms part30
#print axioms new30
#print axioms widened30
#print axioms source30
theorem part31 : (rows[31]?.getD []).filter (fun z=>keepCol 19 8 z.1) =
    (D6Direct562Data.rows[28]?.getD []).map (fun z=>(newCol 19 8 z.1,z.2)) := by
 rw [r31_exact,D6Direct562Data.r28_exact]
 decide +kernel
theorem new31 (j:Fin 3):rowAt 31 (hole 19 8 j.val)=sourceRow 31 (hole 19 8 j.val):=by
 unfold rowAt
 rw [r31_exact]
 revert j;decide +kernel
theorem widened31 (j:Nat)(hj:j<54):sourceRow 31 (newCol 19 8 j)=D6Direct562Source.sourceRow 28 j:=by
 have H:=D6Direct566Source.fast_widen 8 j hj
 change fastColumn 8 (newCol 19 8 j)=D6Direct562Source.fastColumn 8 j at H
 change (let c:=fastColumn 8 (newCol 19 8 j); let f:=RR1296RawMotherExtract.numerator 8 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 8 j;let f:=RR1296RawMotherExtract.numerator 8 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source31 (j:Nat)(hj:j<57):rowAt 31 j=sourceRow 31 j:=by
 rcases hole_or_old 19 8 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 8) (newCol 19 8 k) (keep_old 19 8 k (by decide) hk) (rows[31]?.getD [])
   unfold rowAt
   rw [←E,part31,lookup_map_injective (newCol 19 8) (newCol_injective 19 8)]
   change D6Direct562Data.rowAt 28 k=_
   rw [D6Direct562OriginalDense.rowAt_source 28 k (by decide) hk]
   exact (widened31 k hk).symm
 · rw [←he];exact new31 ⟨k,hk⟩
#print axioms part31
#print axioms new31
#print axioms widened31
#print axioms source31
theorem part32 : (rows[32]?.getD []).filter (fun z=>keepCol 19 8 z.1) =
    (D6Direct562Data.rows[29]?.getD []).map (fun z=>(newCol 19 8 z.1,z.2)) := by
 rw [r32_exact,D6Direct562Data.r29_exact]
 decide +kernel
theorem new32 (j:Fin 3):rowAt 32 (hole 19 8 j.val)=sourceRow 32 (hole 19 8 j.val):=by
 unfold rowAt
 rw [r32_exact]
 revert j;decide +kernel
theorem widened32 (j:Nat)(hj:j<54):sourceRow 32 (newCol 19 8 j)=D6Direct562Source.sourceRow 29 j:=by
 have H:=D6Direct566Source.fast_widen 8 j hj
 change fastColumn 8 (newCol 19 8 j)=D6Direct562Source.fastColumn 8 j at H
 change (let c:=fastColumn 8 (newCol 19 8 j); let f:=RR1296RawMotherExtract.numerator 8 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct562Source.fastColumn 8 j;let f:=RR1296RawMotherExtract.numerator 8 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source32 (j:Nat)(hj:j<57):rowAt 32 j=sourceRow 32 j:=by
 rcases hole_or_old 19 8 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 19 8) (newCol 19 8 k) (keep_old 19 8 k (by decide) hk) (rows[32]?.getD [])
   unfold rowAt
   rw [←E,part32,lookup_map_injective (newCol 19 8) (newCol_injective 19 8)]
   change D6Direct562Data.rowAt 29 k=_
   rw [D6Direct562OriginalDense.rowAt_source 29 k (by decide) hk]
   exact (widened32 k hk).symm
 · rw [←he];exact new32 ⟨k,hk⟩
#print axioms part32
#print axioms new32
#print axioms widened32
#print axioms source32
end D6Direct566SourceRows
