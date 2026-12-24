import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part14:
 (rows[14]?.getD []).filter (fun z=>keepCol (rowDescriptor[14]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 14]?.getD []).map (fun z=>(newCol (rowDescriptor[14]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[14]?.getD []).filter (fun z=>keepCol 6 z.1)= (D6Direct528Data.rows[13]?.getD []).map (fun z=>(newCol 6 z.1,z.2))
 rw [r14_exact,D6Direct528Data.r13_exact]
 decide +kernel
theorem new14 (j:Fin 3):rowAt 14 (hole 6 j.val)=sourceRow 14 (hole 6 j.val):=by
 unfold rowAt
 rw [r14_exact]
 revert j;decide +kernel
theorem source14 (j:Nat)(hj:j<48):rowAt 14 j=sourceRow 14 j:=by
 rcases hole_or_old 6 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 6 k.val=j at hk
   rw [←hk]
   exact old_part_transport 14 k.val (by decide) (by decide) k.isLt part14
 · change hole 6 k.val=j at hk
   rw [←hk];exact new14 k
#print axioms part14
#print axioms new14
#print axioms source14
end D6Direct529SourceProofs