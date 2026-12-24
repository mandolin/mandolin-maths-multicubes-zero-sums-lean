import D6Direct530Source
import D6Direct529SourceReuseCore
import D6Direct529SourceAll
import D6Direct527OriginalDense
import D6DirectOriginalDenseCore
import RR1296D3DenseCancellation
namespace D6Direct530SourceAll
open D6Direct530Data D6Direct530Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup D6DirectOriginalDenseCore RR1296D3DenseCancellation RR1296Portable
open D6Direct529Source (newCol newCol_injective)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem old_rows_same (r:Nat)(hr:r<24)(h10:r≠10):
 (D6Direct529Data.rows[oldIndex r]?.getD [])=rows[r]?.getD []:=by
 have h:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];change D6Direct529Data.rows[0]?.getD []=rows[0]?.getD [];rw [D6Direct529Data.r0_exact,r0_exact];rfl
 · rw [h];change D6Direct529Data.rows[1]?.getD []=rows[1]?.getD [];rw [D6Direct529Data.r1_exact,r1_exact];rfl
 · rw [h];change D6Direct529Data.rows[2]?.getD []=rows[2]?.getD [];rw [D6Direct529Data.r2_exact,r2_exact];rfl
 · rw [h];change D6Direct529Data.rows[3]?.getD []=rows[3]?.getD [];rw [D6Direct529Data.r3_exact,r3_exact];rfl
 · rw [h];change D6Direct529Data.rows[4]?.getD []=rows[4]?.getD [];rw [D6Direct529Data.r4_exact,r4_exact];rfl
 · rw [h];change D6Direct529Data.rows[5]?.getD []=rows[5]?.getD [];rw [D6Direct529Data.r5_exact,r5_exact];rfl
 · rw [h];change D6Direct529Data.rows[6]?.getD []=rows[6]?.getD [];rw [D6Direct529Data.r6_exact,r6_exact];rfl
 · rw [h];change D6Direct529Data.rows[7]?.getD []=rows[7]?.getD [];rw [D6Direct529Data.r7_exact,r7_exact];rfl
 · rw [h];change D6Direct529Data.rows[8]?.getD []=rows[8]?.getD [];rw [D6Direct529Data.r8_exact,r8_exact];rfl
 · rw [h];change D6Direct529Data.rows[9]?.getD []=rows[9]?.getD [];rw [D6Direct529Data.r9_exact,r9_exact];rfl
 · exact False.elim (h10 h)
 · rw [h];change D6Direct529Data.rows[10]?.getD []=rows[11]?.getD [];rw [D6Direct529Data.r10_exact,r11_exact];rfl
 · rw [h];change D6Direct529Data.rows[11]?.getD []=rows[12]?.getD [];rw [D6Direct529Data.r11_exact,r12_exact];rfl
 · rw [h];change D6Direct529Data.rows[12]?.getD []=rows[13]?.getD [];rw [D6Direct529Data.r12_exact,r13_exact];rfl
 · rw [h];change D6Direct529Data.rows[13]?.getD []=rows[14]?.getD [];rw [D6Direct529Data.r13_exact,r14_exact];rfl
 · rw [h];change D6Direct529Data.rows[14]?.getD []=rows[15]?.getD [];rw [D6Direct529Data.r14_exact,r15_exact];rfl
 · rw [h];change D6Direct529Data.rows[15]?.getD []=rows[16]?.getD [];rw [D6Direct529Data.r15_exact,r16_exact];rfl
 · rw [h];change D6Direct529Data.rows[16]?.getD []=rows[17]?.getD [];rw [D6Direct529Data.r16_exact,r17_exact];rfl
 · rw [h];change D6Direct529Data.rows[17]?.getD []=rows[18]?.getD [];rw [D6Direct529Data.r17_exact,r18_exact];rfl
 · rw [h];change D6Direct529Data.rows[18]?.getD []=rows[19]?.getD [];rw [D6Direct529Data.r18_exact,r19_exact];rfl
 · rw [h];change D6Direct529Data.rows[19]?.getD []=rows[20]?.getD [];rw [D6Direct529Data.r19_exact,r20_exact];rfl
 · rw [h];change D6Direct529Data.rows[20]?.getD []=rows[21]?.getD [];rw [D6Direct529Data.r20_exact,r21_exact];rfl
 · rw [h];change D6Direct529Data.rows[21]?.getD []=rows[22]?.getD [];rw [D6Direct529Data.r21_exact,r22_exact];rfl
 · rw [h];change D6Direct529Data.rows[22]?.getD []=rows[23]?.getD [];rw [D6Direct529Data.r22_exact,r23_exact];rfl
theorem part10:
 (rows[10]?.getD []).filter (fun z=>keepCol 0 z.1)=
 (D6Direct527Data.rows[10]?.getD []).map (fun z=>(newCol 0 z.1,z.2)):=by
 rw [r10_exact,D6Direct527Data.r10_exact]
 decide +kernel
theorem new10 (j:Fin 3):rowAt 10 (hole 0 j.val)=sourceRow 10 (hole 0 j.val):=by
 unfold rowAt
 rw [r10_exact]
 revert j;decide +kernel
theorem source10 (j:Nat)(hj:j<48):rowAt 10 j=sourceRow 10 j:=by
 rcases hole_or_old 0 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 0 k.val=j at hk
   rw [←hk]
   have E:=lookup_filter_keep (keepCol 0) (newCol 0 k.val) (keep_old 0 k) (rows[10]?.getD [])
   unfold rowAt
   rw [←E,part10,lookup_map_injective (newCol 0) (newCol_injective 0)]
   change D6Direct527Data.rowAt 10 k.val=_
   rw [D6Direct527OriginalDense.rowAt_source 10 k.val (by decide) k.isLt]
   exact (sourceRow_inserted k.val k.isLt).symm
 · change hole 0 k.val=j at hk
   rw [←hk];exact new10 k
theorem rowAt_source (r j:Nat)(hr:r<24)(hj:j<48):rowAt r j=sourceRow r j:=by
 by_cases h:r=10
 · rw [h];exact source10 j hj
 have hold:oldIndex r<24:=by unfold oldIndex;split <;> omega
 rw [sourceRow_old r j hr h]
 unfold rowAt
 rw [←old_rows_same r hr h]
 exact D6Direct529SourceAll.rowAt_source (oldIndex r) j hold hj
#print axioms old_rows_same
#print axioms part10
#print axioms new10
#print axioms source10
#print axioms rowAt_source
end D6Direct530SourceAll