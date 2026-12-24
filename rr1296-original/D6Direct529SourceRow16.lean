import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part16:
 (rows[16]?.getD []).filter (fun z=>keepCol (rowDescriptor[16]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 16]?.getD []).map (fun z=>(newCol (rowDescriptor[16]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[16]?.getD []).filter (fun z=>keepCol 6 z.1)= (D6Direct528Data.rows[15]?.getD []).map (fun z=>(newCol 6 z.1,z.2))
 rw [r16_exact,D6Direct528Data.r15_exact]
 decide +kernel
theorem new16 (j:Fin 3):rowAt 16 (hole 6 j.val)=sourceRow 16 (hole 6 j.val):=by
 unfold rowAt
 rw [r16_exact]
 revert j;decide +kernel
theorem source16 (j:Nat)(hj:j<48):rowAt 16 j=sourceRow 16 j:=by
 rcases hole_or_old 6 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 6 k.val=j at hk
   rw [←hk]
   exact old_part_transport 16 k.val (by decide) (by decide) k.isLt part16
 · change hole 6 k.val=j at hk
   rw [←hk];exact new16 k
#print axioms part16
#print axioms new16
#print axioms source16
end D6Direct529SourceProofs