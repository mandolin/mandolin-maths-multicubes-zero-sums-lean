import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part17:
 (rows[17]?.getD []).filter (fun z=>keepCol (rowDescriptor[17]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 17]?.getD []).map (fun z=>(newCol (rowDescriptor[17]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[17]?.getD []).filter (fun z=>keepCol 6 z.1)= (D6Direct528Data.rows[16]?.getD []).map (fun z=>(newCol 6 z.1,z.2))
 rw [r17_exact,D6Direct528Data.r16_exact]
 decide +kernel
theorem new17 (j:Fin 3):rowAt 17 (hole 6 j.val)=sourceRow 17 (hole 6 j.val):=by
 unfold rowAt
 rw [r17_exact]
 revert j;decide +kernel
theorem source17 (j:Nat)(hj:j<48):rowAt 17 j=sourceRow 17 j:=by
 rcases hole_or_old 6 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 6 k.val=j at hk
   rw [←hk]
   exact old_part_transport 17 k.val (by decide) (by decide) k.isLt part17
 · change hole 6 k.val=j at hk
   rw [←hk];exact new17 k
#print axioms part17
#print axioms new17
#print axioms source17
end D6Direct529SourceProofs