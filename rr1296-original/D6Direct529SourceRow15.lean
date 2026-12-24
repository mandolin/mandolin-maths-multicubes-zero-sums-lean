import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part15:
 (rows[15]?.getD []).filter (fun z=>keepCol (rowDescriptor[15]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 15]?.getD []).map (fun z=>(newCol (rowDescriptor[15]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[15]?.getD []).filter (fun z=>keepCol 6 z.1)= (D6Direct528Data.rows[14]?.getD []).map (fun z=>(newCol 6 z.1,z.2))
 rw [r15_exact,D6Direct528Data.r14_exact]
 decide +kernel
theorem new15 (j:Fin 3):rowAt 15 (hole 6 j.val)=sourceRow 15 (hole 6 j.val):=by
 unfold rowAt
 rw [r15_exact]
 revert j;decide +kernel
theorem source15 (j:Nat)(hj:j<48):rowAt 15 j=sourceRow 15 j:=by
 rcases hole_or_old 6 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 6 k.val=j at hk
   rw [←hk]
   exact old_part_transport 15 k.val (by decide) (by decide) k.isLt part15
 · change hole 6 k.val=j at hk
   rw [←hk];exact new15 k
#print axioms part15
#print axioms new15
#print axioms source15
end D6Direct529SourceProofs