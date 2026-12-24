import D6Direct533Source
import D6Direct532SourceAll
import D6Direct530SourceBinding
namespace D6Direct533SourceAll
open D6Direct533Data D6Direct533Source D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem old_rows_same (r:Nat)(hr:r<24)(h10:r≠10):
 (D6Direct532Data.rows[oldIndex r]?.getD [])=rows[r]?.getD []:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];change D6Direct532Data.rows[0]?.getD []=rows[0]?.getD [];rw [D6Direct532Data.r0_exact,r0_exact];rfl
 · rw [H];change D6Direct532Data.rows[1]?.getD []=rows[1]?.getD [];rw [D6Direct532Data.r1_exact,r1_exact];rfl
 · rw [H];change D6Direct532Data.rows[2]?.getD []=rows[2]?.getD [];rw [D6Direct532Data.r2_exact,r2_exact];rfl
 · rw [H];change D6Direct532Data.rows[3]?.getD []=rows[3]?.getD [];rw [D6Direct532Data.r3_exact,r3_exact];rfl
 · rw [H];change D6Direct532Data.rows[4]?.getD []=rows[4]?.getD [];rw [D6Direct532Data.r4_exact,r4_exact];rfl
 · rw [H];change D6Direct532Data.rows[5]?.getD []=rows[5]?.getD [];rw [D6Direct532Data.r5_exact,r5_exact];rfl
 · rw [H];change D6Direct532Data.rows[6]?.getD []=rows[6]?.getD [];rw [D6Direct532Data.r6_exact,r6_exact];rfl
 · rw [H];change D6Direct532Data.rows[7]?.getD []=rows[7]?.getD [];rw [D6Direct532Data.r7_exact,r7_exact];rfl
 · rw [H];change D6Direct532Data.rows[8]?.getD []=rows[8]?.getD [];rw [D6Direct532Data.r8_exact,r8_exact];rfl
 · rw [H];change D6Direct532Data.rows[9]?.getD []=rows[9]?.getD [];rw [D6Direct532Data.r9_exact,r9_exact];rfl
 · exact False.elim (h10 H)
 · rw [H];change D6Direct532Data.rows[10]?.getD []=rows[11]?.getD [];rw [D6Direct532Data.r10_exact,r11_exact];rfl
 · rw [H];change D6Direct532Data.rows[11]?.getD []=rows[12]?.getD [];rw [D6Direct532Data.r11_exact,r12_exact];rfl
 · rw [H];change D6Direct532Data.rows[12]?.getD []=rows[13]?.getD [];rw [D6Direct532Data.r12_exact,r13_exact];rfl
 · rw [H];change D6Direct532Data.rows[13]?.getD []=rows[14]?.getD [];rw [D6Direct532Data.r13_exact,r14_exact];rfl
 · rw [H];change D6Direct532Data.rows[14]?.getD []=rows[15]?.getD [];rw [D6Direct532Data.r14_exact,r15_exact];rfl
 · rw [H];change D6Direct532Data.rows[15]?.getD []=rows[16]?.getD [];rw [D6Direct532Data.r15_exact,r16_exact];rfl
 · rw [H];change D6Direct532Data.rows[16]?.getD []=rows[17]?.getD [];rw [D6Direct532Data.r16_exact,r17_exact];rfl
 · rw [H];change D6Direct532Data.rows[17]?.getD []=rows[18]?.getD [];rw [D6Direct532Data.r17_exact,r18_exact];rfl
 · rw [H];change D6Direct532Data.rows[18]?.getD []=rows[19]?.getD [];rw [D6Direct532Data.r18_exact,r19_exact];rfl
 · rw [H];change D6Direct532Data.rows[19]?.getD []=rows[20]?.getD [];rw [D6Direct532Data.r19_exact,r20_exact];rfl
 · rw [H];change D6Direct532Data.rows[20]?.getD []=rows[21]?.getD [];rw [D6Direct532Data.r20_exact,r21_exact];rfl
 · rw [H];change D6Direct532Data.rows[21]?.getD []=rows[22]?.getD [];rw [D6Direct532Data.r21_exact,r22_exact];rfl
 · rw [H];change D6Direct532Data.rows[22]?.getD []=rows[23]?.getD [];rw [D6Direct532Data.r22_exact,r23_exact];rfl
theorem rowAt_source (r j:Nat)(hr:r<24)(hj:j<48):rowAt r j=sourceRow r j:=by
 by_cases h:r=10
 · subst r
   rw [sourceRow_inserted j]
   change D6Direct530Data.rowAt 10 j=D6Direct530Source.sourceRow 10 j
   exact D6Direct530SourceAll.rowAt_source 10 j (by decide) hj
 · have hold:oldIndex r<24:=by unfold oldIndex;split <;> omega
   rw [sourceRow_old r j hr h]
   unfold rowAt
   rw [←old_rows_same r hr h]
   exact D6Direct532SourceAll.rowAt_source (oldIndex r) j hold hj
#print axioms old_rows_same
#print axioms rowAt_source
end D6Direct533SourceAll