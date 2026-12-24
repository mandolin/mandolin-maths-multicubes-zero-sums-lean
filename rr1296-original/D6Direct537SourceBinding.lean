import D6Direct537SourceRow11
import D6Direct537SourceRow12
import D6DirectOriginalDenseCore
import RR1296D3DenseCancellation
namespace D6Direct537SourceBinding
open D6Direct537Data D6Direct537Source D6Direct537SourceRows D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup D6DirectOriginalDenseCore RR1296D3DenseCancellation RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem old_rows_same (r:Nat)(hr:r<27)(h:r<11 ∨ (13≤r∧r<27)):
 (rows[r]?.getD [])=(D6Direct536Data.rows[oldIndex r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
theorem rowAt_source (r j:Nat)(hr:r<27)(hj:j<51):rowAt r j=sourceRow r j:=by
 by_cases h:r<11 ∨ (13≤r∧r<27)
 · have E:=old_rows_same r hr h
   unfold rowAt
   rw [E]
   change D6Direct536Data.rowAt (oldIndex r) j=_
   have ht:oldIndex r<27:=by unfold oldIndex;split <;> (try split) <;> omega
   rw [D6Direct536SourceAll.rowAt_source _ j ht hj]
   exact (sourceRow_old r j hr h).symm
 · have H:r=11 ∨ r=12:=by omega
   rcases H with H | H
   · rw [H];exact source11 j hj
   · rw [H];exact source12 j hj
theorem support_rows (r:Nat)(hr:r<27):supportOK 51 (rows[r]?.getD []):=by
 by_cases h:r<11 ∨ (13≤r∧r<27)
 · rw [old_rows_same r hr h]
   have ht:oldIndex r<27:=by unfold oldIndex;split <;> (try split) <;> omega
   exact D6Direct536SourceAll.support_rows (oldIndex r) ht
 · have H:r=11 ∨ r=12:=by omega
   rcases H with H | H
   · rw [H,r11_exact];decide +kernel
   · rw [H,r12_exact];decide +kernel
#print axioms old_rows_same
#print axioms rowAt_source
#print axioms support_rows
end D6Direct537SourceBinding
