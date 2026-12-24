import D6Direct530OriginalDense
import D6Direct532SourceNew14
import D6Direct532SourceNew15
import D6Direct532SourceNew16
import D6Direct532SourceNew17
import D6Direct532SourceNew23
namespace D6Direct532SourceAll
open D6Direct532Data D6Direct532Source D6Direct532SourceNew D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem old_rows_same (r:Nat)(hr:r<24)(h:r<14 ∨ (18≤r∧r<23)):
 (D6Direct530Data.rows[oldIndex r]?.getD [])=rows[r]?.getD []:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];change D6Direct530Data.rows[0]?.getD []=rows[0]?.getD [];rw [D6Direct530Data.r0_exact,r0_exact];rfl
 · rw [H];change D6Direct530Data.rows[1]?.getD []=rows[1]?.getD [];rw [D6Direct530Data.r1_exact,r1_exact];rfl
 · rw [H];change D6Direct530Data.rows[2]?.getD []=rows[2]?.getD [];rw [D6Direct530Data.r2_exact,r2_exact];rfl
 · rw [H];change D6Direct530Data.rows[3]?.getD []=rows[3]?.getD [];rw [D6Direct530Data.r3_exact,r3_exact];rfl
 · rw [H];change D6Direct530Data.rows[4]?.getD []=rows[4]?.getD [];rw [D6Direct530Data.r4_exact,r4_exact];rfl
 · rw [H];change D6Direct530Data.rows[5]?.getD []=rows[5]?.getD [];rw [D6Direct530Data.r5_exact,r5_exact];rfl
 · rw [H];change D6Direct530Data.rows[6]?.getD []=rows[6]?.getD [];rw [D6Direct530Data.r6_exact,r6_exact];rfl
 · rw [H];change D6Direct530Data.rows[7]?.getD []=rows[7]?.getD [];rw [D6Direct530Data.r7_exact,r7_exact];rfl
 · rw [H];change D6Direct530Data.rows[8]?.getD []=rows[8]?.getD [];rw [D6Direct530Data.r8_exact,r8_exact];rfl
 · rw [H];change D6Direct530Data.rows[9]?.getD []=rows[9]?.getD [];rw [D6Direct530Data.r9_exact,r9_exact];rfl
 · rw [H];change D6Direct530Data.rows[15]?.getD []=rows[10]?.getD [];rw [D6Direct530Data.r15_exact,r10_exact];rfl
 · rw [H];change D6Direct530Data.rows[16]?.getD []=rows[11]?.getD [];rw [D6Direct530Data.r16_exact,r11_exact];rfl
 · rw [H];change D6Direct530Data.rows[17]?.getD []=rows[12]?.getD [];rw [D6Direct530Data.r17_exact,r12_exact];rfl
 · rw [H];change D6Direct530Data.rows[18]?.getD []=rows[13]?.getD [];rw [D6Direct530Data.r18_exact,r13_exact];rfl
 · omega
 · omega
 · omega
 · omega
 · rw [H];change D6Direct530Data.rows[19]?.getD []=rows[18]?.getD [];rw [D6Direct530Data.r19_exact,r18_exact];rfl
 · rw [H];change D6Direct530Data.rows[20]?.getD []=rows[19]?.getD [];rw [D6Direct530Data.r20_exact,r19_exact];rfl
 · rw [H];change D6Direct530Data.rows[21]?.getD []=rows[20]?.getD [];rw [D6Direct530Data.r21_exact,r20_exact];rfl
 · rw [H];change D6Direct530Data.rows[22]?.getD []=rows[21]?.getD [];rw [D6Direct530Data.r22_exact,r21_exact];rfl
 · rw [H];change D6Direct530Data.rows[23]?.getD []=rows[22]?.getD [];rw [D6Direct530Data.r23_exact,r22_exact];rfl
 · omega
theorem rowAt_source (r j:Nat)(hr:r<24)(hj:j<48):rowAt r j=sourceRow r j:=by
 by_cases h:r<14 ∨ (18≤r∧r<23)
 · have hold:oldIndex r<24:=by unfold oldIndex;by_cases h1:r<10 <;> by_cases h2:r<14 <;> simp [h1,h2] <;> omega
   rw [sourceRow_old r j hr h]
   unfold rowAt
   rw [←old_rows_same r hr h]
   exact D6Direct530OriginalDense.rowAt_source (oldIndex r) j hold hj
 · have H:r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=23:=by omega
   rcases H with H | H | H | H | H
   · rw [H];exact source14 j hj
   · rw [H];exact source15 j hj
   · rw [H];exact source16 j hj
   · rw [H];exact source17 j hj
   · rw [H];exact source23 j hj
#print axioms old_rows_same
#print axioms rowAt_source
end D6Direct532SourceAll