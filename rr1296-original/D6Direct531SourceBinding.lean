import D6Direct528OriginalDense
import D6Direct531SourceNew14
import D6Direct531SourceNew15
import D6Direct531SourceNew16
namespace D6Direct531SourceAll
open D6Direct531Data D6Direct531Source D6Direct531SourceNew D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem old_rows_same (r:Nat)(hr:r<21)(h:r<13 ∨ 17≤r):
 (D6Direct528Data.rows[oldIndex r]?.getD [])=rows[r]?.getD []:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];change D6Direct528Data.rows[0]?.getD []=rows[0]?.getD [];rw [D6Direct528Data.r0_exact,r0_exact];rfl
 · rw [H];change D6Direct528Data.rows[1]?.getD []=rows[1]?.getD [];rw [D6Direct528Data.r1_exact,r1_exact];rfl
 · rw [H];change D6Direct528Data.rows[2]?.getD []=rows[2]?.getD [];rw [D6Direct528Data.r2_exact,r2_exact];rfl
 · rw [H];change D6Direct528Data.rows[3]?.getD []=rows[3]?.getD [];rw [D6Direct528Data.r3_exact,r3_exact];rfl
 · rw [H];change D6Direct528Data.rows[4]?.getD []=rows[4]?.getD [];rw [D6Direct528Data.r4_exact,r4_exact];rfl
 · rw [H];change D6Direct528Data.rows[5]?.getD []=rows[5]?.getD [];rw [D6Direct528Data.r5_exact,r5_exact];rfl
 · rw [H];change D6Direct528Data.rows[6]?.getD []=rows[6]?.getD [];rw [D6Direct528Data.r6_exact,r6_exact];rfl
 · rw [H];change D6Direct528Data.rows[7]?.getD []=rows[7]?.getD [];rw [D6Direct528Data.r7_exact,r7_exact];rfl
 · rw [H];change D6Direct528Data.rows[8]?.getD []=rows[8]?.getD [];rw [D6Direct528Data.r8_exact,r8_exact];rfl
 · rw [H];change D6Direct528Data.rows[13]?.getD []=rows[9]?.getD [];rw [D6Direct528Data.r13_exact,r9_exact];rfl
 · rw [H];change D6Direct528Data.rows[14]?.getD []=rows[10]?.getD [];rw [D6Direct528Data.r14_exact,r10_exact];rfl
 · rw [H];change D6Direct528Data.rows[15]?.getD []=rows[11]?.getD [];rw [D6Direct528Data.r15_exact,r11_exact];rfl
 · rw [H];change D6Direct528Data.rows[16]?.getD []=rows[12]?.getD [];rw [D6Direct528Data.r16_exact,r12_exact];rfl
 · omega
 · omega
 · omega
 · omega
 · rw [H];change D6Direct528Data.rows[17]?.getD []=rows[17]?.getD [];rw [D6Direct528Data.r17_exact,r17_exact];rfl
 · rw [H];change D6Direct528Data.rows[18]?.getD []=rows[18]?.getD [];rw [D6Direct528Data.r18_exact,r18_exact];rfl
 · rw [H];change D6Direct528Data.rows[19]?.getD []=rows[19]?.getD [];rw [D6Direct528Data.r19_exact,r19_exact];rfl
 · rw [H];change D6Direct528Data.rows[20]?.getD []=rows[20]?.getD [];rw [D6Direct528Data.r20_exact,r20_exact];rfl
theorem rowAt_source (r j:Nat)(hr:r<21)(hj:j<45):rowAt r j=sourceRow r j:=by
 by_cases h:r<13 ∨ 17≤r
 · have hold:oldIndex r<21:=by unfold oldIndex;by_cases h1:r<9 <;> by_cases h2:r<13 <;> simp [h1,h2] <;> omega
   rw [sourceRow_old r j hr h]
   unfold rowAt
   rw [←old_rows_same r hr h]
   exact D6Direct528OriginalDense.rowAt_source (oldIndex r) j hold hj
 · have H:r=13 ∨ r=14 ∨ r=15 ∨ r=16:=by omega
   rcases H with H | H | H | H
   · rw [H];exact source_new13 j hj
   · rw [H];exact source_new14 j hj
   · rw [H];exact source_new15 j hj
   · rw [H];exact source_new16 j hj
#print axioms old_rows_same
#print axioms rowAt_source
end D6Direct531SourceAll