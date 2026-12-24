import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part13:
 (rows[13]?.getD []).filter (fun z=>keepCol (rowDescriptor[13]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 13]?.getD []).map (fun z=>(newCol (rowDescriptor[13]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[13]?.getD []).filter (fun z=>keepCol 5 z.1)= (D6Direct528Data.rows[12]?.getD []).map (fun z=>(newCol 5 z.1,z.2))
 rw [r13_exact,D6Direct528Data.r12_exact]
 decide +kernel
theorem new13 (j:Fin 3):rowAt 13 (hole 5 j.val)=sourceRow 13 (hole 5 j.val):=by
 unfold rowAt
 rw [r13_exact]
 revert j;decide +kernel
theorem source13 (j:Nat)(hj:j<48):rowAt 13 j=sourceRow 13 j:=by
 rcases hole_or_old 5 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 5 k.val=j at hk
   rw [←hk]
   exact old_part_transport 13 k.val (by decide) (by decide) k.isLt part13
 · change hole 5 k.val=j at hk
   rw [←hk];exact new13 k
#print axioms part13
#print axioms new13
#print axioms source13
end D6Direct529SourceProofs