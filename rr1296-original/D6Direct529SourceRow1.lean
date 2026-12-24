import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part1:
 (rows[1]?.getD []).filter (fun z=>keepCol (rowDescriptor[1]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 1]?.getD []).map (fun z=>(newCol (rowDescriptor[1]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[1]?.getD []).filter (fun z=>keepCol 1 z.1)= (D6Direct528Data.rows[1]?.getD []).map (fun z=>(newCol 1 z.1,z.2))
 rw [r1_exact,D6Direct528Data.r1_exact]
 decide +kernel
theorem new1 (j:Fin 3):rowAt 1 (hole 1 j.val)=sourceRow 1 (hole 1 j.val):=by
 unfold rowAt
 rw [r1_exact]
 revert j;decide +kernel
theorem source1 (j:Nat)(hj:j<48):rowAt 1 j=sourceRow 1 j:=by
 rcases hole_or_old 1 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 1 k.val=j at hk
   rw [←hk]
   exact old_part_transport 1 k.val (by decide) (by decide) k.isLt part1
 · change hole 1 k.val=j at hk
   rw [←hk];exact new1 k
#print axioms part1
#print axioms new1
#print axioms source1
end D6Direct529SourceProofs