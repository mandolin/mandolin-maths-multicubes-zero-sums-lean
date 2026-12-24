import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part10:
 (rows[10]?.getD []).filter (fun z=>keepCol (rowDescriptor[10]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 10]?.getD []).map (fun z=>(newCol (rowDescriptor[10]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[10]?.getD []).filter (fun z=>keepCol 5 z.1)= (D6Direct528Data.rows[9]?.getD []).map (fun z=>(newCol 5 z.1,z.2))
 rw [r10_exact,D6Direct528Data.r9_exact]
 decide +kernel
theorem new10 (j:Fin 3):rowAt 10 (hole 5 j.val)=sourceRow 10 (hole 5 j.val):=by
 unfold rowAt
 rw [r10_exact]
 revert j;decide +kernel
theorem source10 (j:Nat)(hj:j<48):rowAt 10 j=sourceRow 10 j:=by
 rcases hole_or_old 5 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 5 k.val=j at hk
   rw [←hk]
   exact old_part_transport 10 k.val (by decide) (by decide) k.isLt part10
 · change hole 5 k.val=j at hk
   rw [←hk];exact new10 k
#print axioms part10
#print axioms new10
#print axioms source10
end D6Direct529SourceProofs