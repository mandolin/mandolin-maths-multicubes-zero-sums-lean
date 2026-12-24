import D6Direct529SourceReuseCore
namespace D6Direct529SourceProofs
open D6Direct529Data D6Direct529Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part11:
 (rows[11]?.getD []).filter (fun z=>keepCol (rowDescriptor[11]?.getD (0,0)).1 z.1)=
 (D6Direct528Data.rows[oldIndex 11]?.getD []).map (fun z=>(newCol (rowDescriptor[11]?.getD (0,0)).1 z.1,z.2)):=by
 change (rows[11]?.getD []).filter (fun z=>keepCol 5 z.1)= (D6Direct528Data.rows[10]?.getD []).map (fun z=>(newCol 5 z.1,z.2))
 rw [r11_exact,D6Direct528Data.r10_exact]
 decide +kernel
theorem new11 (j:Fin 3):rowAt 11 (hole 5 j.val)=sourceRow 11 (hole 5 j.val):=by
 unfold rowAt
 rw [r11_exact]
 revert j;decide +kernel
theorem source11 (j:Nat)(hj:j<48):rowAt 11 j=sourceRow 11 j:=by
 rcases hole_or_old 5 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 5 k.val=j at hk
   rw [←hk]
   exact old_part_transport 11 k.val (by decide) (by decide) k.isLt part11
 · change hole 5 k.val=j at hk
   rw [←hk];exact new11 k
#print axioms part11
#print axioms new11
#print axioms source11
end D6Direct529SourceProofs