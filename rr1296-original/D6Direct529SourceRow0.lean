import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part0:
 (rows[0]?.getD []).filter (fun z=>keepCol (rowDescriptor[0]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 0]?.getD []).map (fun z=>(newCol (rowDescriptor[0]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[0]?.getD []).filter (fun z=>keepCol 1 z.1)= (D6Direct528Data.rows[0]?.getD []).map (fun z=>(newCol 1 z.1,z.2))
 rw [r0_exact,D6Direct528Data.r0_exact]
 decide +kernel
theorem new0 (j:Fin 3):rowAt 0 (hole 1 j.val)=sourceRow 0 (hole 1 j.val):=by
 unfold rowAt
 rw [r0_exact]
 revert j;decide +kernel
theorem source0 (j:Nat)(hj:j<48):rowAt 0 j=sourceRow 0 j:=by
 rcases hole_or_old 1 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 1 k.val=j at hk
   rw [←hk]
   exact old_part_transport 0 k.val (by decide) (by decide) k.isLt part0
 · change hole 1 k.val=j at hk
   rw [←hk];exact new0 k
#print axioms part0
#print axioms new0
#print axioms source0
end D6Direct529SourceProofs