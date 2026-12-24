import D6Direct534Source
import D6Direct533SourceAll
import D6Direct530SourceBinding
namespace D6Direct534SourceAll
open D6Direct534Data D6Direct534Source D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem old_rows_same (r:Nat)(hr:r<24)(h9:r≠9)(h10:r≠10):
 (D6Direct533Data.rows[r]?.getD [])=rows[r]?.getD []:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H,D6Direct533Data.r0_exact,r0_exact];rfl
 · rw [H,D6Direct533Data.r1_exact,r1_exact];rfl
 · rw [H,D6Direct533Data.r2_exact,r2_exact];rfl
 · rw [H,D6Direct533Data.r3_exact,r3_exact];rfl
 · rw [H,D6Direct533Data.r4_exact,r4_exact];rfl
 · rw [H,D6Direct533Data.r5_exact,r5_exact];rfl
 · rw [H,D6Direct533Data.r6_exact,r6_exact];rfl
 · rw [H,D6Direct533Data.r7_exact,r7_exact];rfl
 · rw [H,D6Direct533Data.r8_exact,r8_exact];rfl
 · exact False.elim (h9 H)
 · exact False.elim (h10 H)
 · rw [H,D6Direct533Data.r11_exact,r11_exact];rfl
 · rw [H,D6Direct533Data.r12_exact,r12_exact];rfl
 · rw [H,D6Direct533Data.r13_exact,r13_exact];rfl
 · rw [H,D6Direct533Data.r14_exact,r14_exact];rfl
 · rw [H,D6Direct533Data.r15_exact,r15_exact];rfl
 · rw [H,D6Direct533Data.r16_exact,r16_exact];rfl
 · rw [H,D6Direct533Data.r17_exact,r17_exact];rfl
 · rw [H,D6Direct533Data.r18_exact,r18_exact];rfl
 · rw [H,D6Direct533Data.r19_exact,r19_exact];rfl
 · rw [H,D6Direct533Data.r20_exact,r20_exact];rfl
 · rw [H,D6Direct533Data.r21_exact,r21_exact];rfl
 · rw [H,D6Direct533Data.r22_exact,r22_exact];rfl
 · rw [H,D6Direct533Data.r23_exact,r23_exact];rfl
theorem rowAt_source (r j:Nat)(hr:r<24)(hj:j<48):rowAt r j=sourceRow r j:=by
 by_cases h9:r=9
 · subst r
   rw [sourceRow_inserted9 j]
   change D6Direct530Data.rowAt 11 j=D6Direct530Source.sourceRow 11 j
   exact D6Direct530SourceAll.rowAt_source 11 j (by decide) hj
 by_cases h10:r=10
 · subst r
   rw [sourceRow_inserted10 j]
   change D6Direct530Data.rowAt 12 j=D6Direct530Source.sourceRow 12 j
   exact D6Direct530SourceAll.rowAt_source 12 j (by decide) hj
 rw [sourceRow_old r j hr h9 h10]
 unfold rowAt
 rw [←old_rows_same r hr h9 h10]
 exact D6Direct533SourceAll.rowAt_source r j hr hj
#print axioms old_rows_same
#print axioms rowAt_source
end D6Direct534SourceAll