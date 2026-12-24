import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part18:
 (rows[18]?.getD []).filter (fun z=>keepCol (rowDescriptor[18]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 18]?.getD []).map (fun z=>(newCol (rowDescriptor[18]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[18]?.getD []).filter (fun z=>keepCol 7 z.1)= (D6Direct528Data.rows[17]?.getD []).map (fun z=>(newCol 7 z.1,z.2))
 rw [r18_exact,D6Direct528Data.r17_exact]
 decide +kernel
theorem new18 (j:Fin 3):rowAt 18 (hole 7 j.val)=sourceRow 18 (hole 7 j.val):=by
 unfold rowAt
 rw [r18_exact]
 revert j;decide +kernel
theorem source18 (j:Nat)(hj:j<48):rowAt 18 j=sourceRow 18 j:=by
 rcases hole_or_old 7 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 7 k.val=j at hk
   rw [←hk]
   exact old_part_transport 18 k.val (by decide) (by decide) k.isLt part18
 · change hole 7 k.val=j at hk
   rw [←hk];exact new18 k
#print axioms part18
#print axioms new18
#print axioms source18
end D6Direct529SourceProofs