import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part6:
 (rows[6]?.getD []).filter (fun z=>keepCol (rowDescriptor[6]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 6]?.getD []).map (fun z=>(newCol (rowDescriptor[6]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[6]?.getD []).filter (fun z=>keepCol 2 z.1)= (D6Direct528Data.rows[6]?.getD []).map (fun z=>(newCol 2 z.1,z.2))
 rw [r6_exact,D6Direct528Data.r6_exact]
 decide +kernel
theorem new6 (j:Fin 3):rowAt 6 (hole 2 j.val)=sourceRow 6 (hole 2 j.val):=by
 unfold rowAt
 rw [r6_exact]
 revert j;decide +kernel
theorem source6 (j:Nat)(hj:j<48):rowAt 6 j=sourceRow 6 j:=by
 rcases hole_or_old 2 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 2 k.val=j at hk
   rw [←hk]
   exact old_part_transport 6 k.val (by decide) (by decide) k.isLt part6
 · change hole 2 k.val=j at hk
   rw [←hk];exact new6 k
#print axioms part6
#print axioms new6
#print axioms source6
end D6Direct529SourceProofs