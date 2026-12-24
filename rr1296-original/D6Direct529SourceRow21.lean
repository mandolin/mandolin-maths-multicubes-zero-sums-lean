import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part21:
 (rows[21]?.getD []).filter (fun z=>keepCol (rowDescriptor[21]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 21]?.getD []).map (fun z=>(newCol (rowDescriptor[21]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[21]?.getD []).filter (fun z=>keepCol 7 z.1)= (D6Direct528Data.rows[20]?.getD []).map (fun z=>(newCol 7 z.1,z.2))
 rw [r21_exact,D6Direct528Data.r20_exact]
 decide +kernel
theorem new21 (j:Fin 3):rowAt 21 (hole 7 j.val)=sourceRow 21 (hole 7 j.val):=by
 unfold rowAt
 rw [r21_exact]
 revert j;decide +kernel
theorem source21 (j:Nat)(hj:j<48):rowAt 21 j=sourceRow 21 j:=by
 rcases hole_or_old 7 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 7 k.val=j at hk
   rw [←hk]
   exact old_part_transport 21 k.val (by decide) (by decide) k.isLt part21
 · change hole 7 k.val=j at hk
   rw [←hk];exact new21 k
#print axioms part21
#print axioms new21
#print axioms source21
end D6Direct529SourceProofs