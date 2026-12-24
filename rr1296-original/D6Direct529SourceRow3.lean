import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part3:
 (rows[3]?.getD []).filter (fun z=>keepCol (rowDescriptor[3]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 3]?.getD []).map (fun z=>(newCol (rowDescriptor[3]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[3]?.getD []).filter (fun z=>keepCol 2 z.1)= (D6Direct528Data.rows[3]?.getD []).map (fun z=>(newCol 2 z.1,z.2))
 rw [r3_exact,D6Direct528Data.r3_exact]
 decide +kernel
theorem new3 (j:Fin 3):rowAt 3 (hole 2 j.val)=sourceRow 3 (hole 2 j.val):=by
 unfold rowAt
 rw [r3_exact]
 revert j;decide +kernel
theorem source3 (j:Nat)(hj:j<48):rowAt 3 j=sourceRow 3 j:=by
 rcases hole_or_old 2 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 2 k.val=j at hk
   rw [←hk]
   exact old_part_transport 3 k.val (by decide) (by decide) k.isLt part3
 · change hole 2 k.val=j at hk
   rw [←hk];exact new3 k
#print axioms part3
#print axioms new3
#print axioms source3
end D6Direct529SourceProofs