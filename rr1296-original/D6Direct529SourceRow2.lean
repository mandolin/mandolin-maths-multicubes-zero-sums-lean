import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part2:
 (rows[2]?.getD []).filter (fun z=>keepCol (rowDescriptor[2]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 2]?.getD []).map (fun z=>(newCol (rowDescriptor[2]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[2]?.getD []).filter (fun z=>keepCol 1 z.1)= (D6Direct528Data.rows[2]?.getD []).map (fun z=>(newCol 1 z.1,z.2))
 rw [r2_exact,D6Direct528Data.r2_exact]
 decide +kernel
theorem new2 (j:Fin 3):rowAt 2 (hole 1 j.val)=sourceRow 2 (hole 1 j.val):=by
 unfold rowAt
 rw [r2_exact]
 revert j;decide +kernel
theorem source2 (j:Nat)(hj:j<48):rowAt 2 j=sourceRow 2 j:=by
 rcases hole_or_old 1 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 1 k.val=j at hk
   rw [←hk]
   exact old_part_transport 2 k.val (by decide) (by decide) k.isLt part2
 · change hole 1 k.val=j at hk
   rw [←hk];exact new2 k
#print axioms part2
#print axioms new2
#print axioms source2
end D6Direct529SourceProofs