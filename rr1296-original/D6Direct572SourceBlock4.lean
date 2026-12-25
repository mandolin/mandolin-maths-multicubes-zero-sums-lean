import D6Direct572Source
namespace D6Direct572SourceRows
open D6Direct572Data D6Direct572Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part12 : (rows[12]?.getD []).filter (fun z=>keepCol 14 4 z.1) =
    (D6Direct571Data.rows[12]?.getD []).map (fun z=>(newCol 14 4 z.1,z.2)) := by
 rw [r12_exact,D6Direct571Data.r12_exact]
 decide +kernel
theorem new12 (j:Fin 3):rowAt 12 (hole 14 4 j.val)=sourceRow 12 (hole 14 4 j.val):=by
 unfold rowAt
 rw [r12_exact]
 revert j;decide +kernel
theorem widened12 (j:Nat)(hj:j<39):sourceRow 12 (newCol 14 4 j)=D6Direct571Source.sourceRow 12 j:=by
 have H:=D6Direct572Source.fast_widen 4 j hj
 change fastColumn 4 (newCol 14 4 j)=D6Direct571Source.fastColumn 4 j at H
 change (let c:=fastColumn 4 (newCol 14 4 j); let f:=RR1296RawMotherExtract.numerator 4 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct571Source.fastColumn 4 j;let f:=RR1296RawMotherExtract.numerator 4 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source12 (j:Nat)(hj:j<42):rowAt 12 j=sourceRow 12 j:=by
 rcases hole_or_old 14 4 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 14 4) (newCol 14 4 k) (keep_old 14 4 k (by decide) hk) (rows[12]?.getD [])
   unfold rowAt
   rw [←E,part12,lookup_map_injective (newCol 14 4) (newCol_injective 14 4)]
   change D6Direct571Data.rowAt 12 k=_
   rw [D6Direct571SourceAll.rowAt_source 12 k (by decide) hk]
   exact (widened12 k hk).symm
 · rw [←he];exact new12 ⟨k,hk⟩
#print axioms part12
#print axioms new12
#print axioms widened12
#print axioms source12
theorem part13 : (rows[13]?.getD []).filter (fun z=>keepCol 14 4 z.1) =
    (D6Direct569Data.rows[13]?.getD []).map (fun z=>(newCol 14 4 z.1,z.2)) := by
 rw [r13_exact,D6Direct569Data.r13_exact]
 decide +kernel
theorem new13 (j:Fin 3):rowAt 13 (hole 14 4 j.val)=sourceRow 13 (hole 14 4 j.val):=by
 unfold rowAt
 rw [r13_exact]
 revert j;decide +kernel
theorem widened13 (j:Nat)(hj:j<39):sourceRow 13 (newCol 14 4 j)=D6Direct569Source.sourceRow 13 j:=by
 have H:=D6Direct572Source.fast_widen 4 j hj
 change fastColumn 4 (newCol 14 4 j)=D6Direct569Source.fastColumn 4 j at H
 change (let c:=fastColumn 4 (newCol 14 4 j); let f:=RR1296RawMotherExtract.numerator 4 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct569Source.fastColumn 4 j;let f:=RR1296RawMotherExtract.numerator 4 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source13 (j:Nat)(hj:j<42):rowAt 13 j=sourceRow 13 j:=by
 rcases hole_or_old 14 4 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 14 4) (newCol 14 4 k) (keep_old 14 4 k (by decide) hk) (rows[13]?.getD [])
   unfold rowAt
   rw [←E,part13,lookup_map_injective (newCol 14 4) (newCol_injective 14 4)]
   change D6Direct569Data.rowAt 13 k=_
   rw [D6Direct569SourceAll.rowAt_source 13 k (by decide) hk]
   exact (widened13 k hk).symm
 · rw [←he];exact new13 ⟨k,hk⟩
#print axioms part13
#print axioms new13
#print axioms widened13
#print axioms source13
theorem part14 : (rows[14]?.getD []).filter (fun z=>keepCol 14 5 z.1) =
    (D6Direct571Data.rows[13]?.getD []).map (fun z=>(newCol 14 5 z.1,z.2)) := by
 rw [r14_exact,D6Direct571Data.r13_exact]
 decide +kernel
theorem new14 (j:Fin 3):rowAt 14 (hole 14 5 j.val)=sourceRow 14 (hole 14 5 j.val):=by
 unfold rowAt
 rw [r14_exact]
 revert j;decide +kernel
theorem widened14 (j:Nat)(hj:j<39):sourceRow 14 (newCol 14 5 j)=D6Direct571Source.sourceRow 13 j:=by
 have H:=D6Direct572Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 14 5 j)=D6Direct571Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 14 5 j); let f:=RR1296RawMotherExtract.numerator 5 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct571Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source14 (j:Nat)(hj:j<42):rowAt 14 j=sourceRow 14 j:=by
 rcases hole_or_old 14 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 14 5) (newCol 14 5 k) (keep_old 14 5 k (by decide) hk) (rows[14]?.getD [])
   unfold rowAt
   rw [←E,part14,lookup_map_injective (newCol 14 5) (newCol_injective 14 5)]
   change D6Direct571Data.rowAt 13 k=_
   rw [D6Direct571SourceAll.rowAt_source 13 k (by decide) hk]
   exact (widened14 k hk).symm
 · rw [←he];exact new14 ⟨k,hk⟩
#print axioms part14
#print axioms new14
#print axioms widened14
#print axioms source14
end D6Direct572SourceRows
