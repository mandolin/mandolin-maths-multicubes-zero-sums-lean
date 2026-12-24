import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part19:
 (rows[19]?.getD []).filter (fun z=>keepCol (rowDescriptor[19]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 19]?.getD []).map (fun z=>(newCol (rowDescriptor[19]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[19]?.getD []).filter (fun z=>keepCol 7 z.1)= (D6Direct528Data.rows[18]?.getD []).map (fun z=>(newCol 7 z.1,z.2))
 rw [r19_exact,D6Direct528Data.r18_exact]
 decide +kernel
theorem new19 (j:Fin 3):rowAt 19 (hole 7 j.val)=sourceRow 19 (hole 7 j.val):=by
 unfold rowAt
 rw [r19_exact]
 revert j;decide +kernel
theorem source19 (j:Nat)(hj:j<48):rowAt 19 j=sourceRow 19 j:=by
 rcases hole_or_old 7 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 7 k.val=j at hk
   rw [←hk]
   exact old_part_transport 19 k.val (by decide) (by decide) k.isLt part19
 · change hole 7 k.val=j at hk
   rw [←hk];exact new19 k
#print axioms part19
#print axioms new19
#print axioms source19
end D6Direct529SourceProofs