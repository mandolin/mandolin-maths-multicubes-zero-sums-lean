import D6Direct572Source
namespace D6Direct572SourceRows
open D6Direct572Data D6Direct572Source D6DirectWeightedBasisCore D6SourceWidenCore D6Direct529SourceReuseCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part15 : (rows[15]?.getD []).filter (fun z=>keepCol 14 5 z.1) =
    (D6Direct571Data.rows[14]?.getD []).map (fun z=>(newCol 14 5 z.1,z.2)) := by
 rw [r15_exact,D6Direct571Data.r14_exact]
 decide +kernel
theorem new15 (j:Fin 3):rowAt 15 (hole 14 5 j.val)=sourceRow 15 (hole 14 5 j.val):=by
 unfold rowAt
 rw [r15_exact]
 revert j;decide +kernel
theorem widened15 (j:Nat)(hj:j<39):sourceRow 15 (newCol 14 5 j)=D6Direct571Source.sourceRow 14 j:=by
 have H:=D6Direct572Source.fast_widen 5 j hj
 change fastColumn 5 (newCol 14 5 j)=D6Direct571Source.fastColumn 5 j at H
 change (let c:=fastColumn 5 (newCol 14 5 j); let f:=RR1296RawMotherExtract.numerator 5 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct571Source.fastColumn 5 j;let f:=RR1296RawMotherExtract.numerator 5 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source15 (j:Nat)(hj:j<42):rowAt 15 j=sourceRow 15 j:=by
 rcases hole_or_old 14 5 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 14 5) (newCol 14 5 k) (keep_old 14 5 k (by decide) hk) (rows[15]?.getD [])
   unfold rowAt
   rw [←E,part15,lookup_map_injective (newCol 14 5) (newCol_injective 14 5)]
   change D6Direct571Data.rowAt 14 k=_
   rw [D6Direct571SourceAll.rowAt_source 14 k (by decide) hk]
   exact (widened15 k hk).symm
 · rw [←he];exact new15 ⟨k,hk⟩
#print axioms part15
#print axioms new15
#print axioms widened15
#print axioms source15
theorem part16 : (rows[16]?.getD []).filter (fun z=>keepCol 14 8 z.1) =
    (D6Direct569Data.rows[14]?.getD []).map (fun z=>(newCol 14 8 z.1,z.2)) := by
 rw [r16_exact,D6Direct569Data.r14_exact]
 decide +kernel
theorem new16 (j:Fin 3):rowAt 16 (hole 14 8 j.val)=sourceRow 16 (hole 14 8 j.val):=by
 unfold rowAt
 rw [r16_exact]
 revert j;decide +kernel
theorem widened16 (j:Nat)(hj:j<39):sourceRow 16 (newCol 14 8 j)=D6Direct569Source.sourceRow 14 j:=by
 have H:=D6Direct572Source.fast_widen 8 j hj
 change fastColumn 8 (newCol 14 8 j)=D6Direct569Source.fastColumn 8 j at H
 change (let c:=fastColumn 8 (newCol 14 8 j); let f:=RR1296RawMotherExtract.numerator 8 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct569Source.fastColumn 8 j;let f:=RR1296RawMotherExtract.numerator 8 0 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source16 (j:Nat)(hj:j<42):rowAt 16 j=sourceRow 16 j:=by
 rcases hole_or_old 14 8 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 14 8) (newCol 14 8 k) (keep_old 14 8 k (by decide) hk) (rows[16]?.getD [])
   unfold rowAt
   rw [←E,part16,lookup_map_injective (newCol 14 8) (newCol_injective 14 8)]
   change D6Direct569Data.rowAt 14 k=_
   rw [D6Direct569SourceAll.rowAt_source 14 k (by decide) hk]
   exact (widened16 k hk).symm
 · rw [←he];exact new16 ⟨k,hk⟩
#print axioms part16
#print axioms new16
#print axioms widened16
#print axioms source16
theorem part17 : (rows[17]?.getD []).filter (fun z=>keepCol 14 8 z.1) =
    (D6Direct568Data.rows[14]?.getD []).map (fun z=>(newCol 14 8 z.1,z.2)) := by
 rw [r17_exact,D6Direct568Data.r14_exact]
 decide +kernel
theorem new17 (j:Fin 3):rowAt 17 (hole 14 8 j.val)=sourceRow 17 (hole 14 8 j.val):=by
 unfold rowAt
 rw [r17_exact]
 revert j;decide +kernel
theorem widened17 (j:Nat)(hj:j<39):sourceRow 17 (newCol 14 8 j)=D6Direct568Source.sourceRow 14 j:=by
 have H:=D6Direct572Source.fast_widen 8 j hj
 change fastColumn 8 (newCol 14 8 j)=D6Direct568Source.fastColumn 8 j at H
 change (let c:=fastColumn 8 (newCol 14 8 j); let f:=RR1296RawMotherExtract.numerator 8 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int)) = (let c:=D6Direct568Source.fastColumn 8 j;let f:=RR1296RawMotherExtract.numerator 8 1 c; (⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩:Six Int))
 dsimp only
 rw [H]
theorem source17 (j:Nat)(hj:j<42):rowAt 17 j=sourceRow 17 j:=by
 rcases hole_or_old 14 8 j (by decide) hj with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
 · rw [←he]
   have E:=lookup_filter_keep (keepCol 14 8) (newCol 14 8 k) (keep_old 14 8 k (by decide) hk) (rows[17]?.getD [])
   unfold rowAt
   rw [←E,part17,lookup_map_injective (newCol 14 8) (newCol_injective 14 8)]
   change D6Direct568Data.rowAt 14 k=_
   rw [D6Direct568SourceAll.rowAt_source 14 k (by decide) hk]
   exact (widened17 k hk).symm
 · rw [←he];exact new17 ⟨k,hk⟩
#print axioms part17
#print axioms new17
#print axioms widened17
#print axioms source17
end D6Direct572SourceRows
