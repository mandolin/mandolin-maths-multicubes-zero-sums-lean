import RR1296D4B2MasterSelectedColumns
import RR1296D4B2MasterFrozenGroup0Check
import RR1296D4B2MasterFrozenGroup1Check
import RR1296D4B2MasterFrozenGroup2Check
import RR1296D4B2MasterFrozenGroup3Check
import RR1296D4B2MasterFrozenGroup4Check
import RR1296D4B2MasterFrozenGroup5Check
import RR1296D4B2MasterFrozenGroup6Check
import RR1296D4B2MasterFrozenGroup7Check
import RR1296D4B2MasterFrozenGroup8Check
namespace RR1296D4B2MasterAllRows
open Multicubes RR1296D3Bridge RR1296D4B2MasterRawSimple RR1296D4B2MasterRawSixEval RR1296D4B2MasterSelectedColumns
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1500000
def wholeRaw (g h:Nat)(j:Fin 66):Raw:=
 if g=0 then RR1296D4B2MasterFrozenGroup0.raw ⟨h%3,by omega⟩ j
 else if g=1 then RR1296D4B2MasterFrozenGroup1.raw ⟨h%3,by omega⟩ j
 else if g=2 then RR1296D4B2MasterFrozenGroup2.raw ⟨h%6,by omega⟩ j
 else if g=3 then RR1296D4B2MasterFrozenGroup3.raw ⟨h%6,by omega⟩ j
 else if g=4 then RR1296D4B2MasterFrozenGroup4.raw ⟨h%2,by omega⟩ j
 else if g=5 then RR1296D4B2MasterFrozenGroup5.raw ⟨h%4,by omega⟩ j
 else if g=6 then RR1296D4B2MasterFrozenGroup6.raw ⟨h%8,by omega⟩ j
 else if g=7 then RR1296D4B2MasterFrozenGroup7.raw ⟨h%8,by omega⟩ j
 else RR1296D4B2MasterFrozenGroup8.raw ⟨h%2,by omega⟩ j
lemma wholeRaw_eval (u i:K)(hu:u^3=2)(hi:i^2= -1)(g:Fin 9)(h:Nat)(hh:h<rrBlockRows.getD g.val 0)(j:Fin 66):
 emb u i (wholeRaw g.val h j)=rrFixedJet u i g.val h (masterMon j).1 (masterMon j).2:=by
 fin_cases g
 · change emb u i (wholeRaw 0 h j)=rrFixedJet u i 0 h (masterMon j).1 (masterMon j).2
   have hh':h<3:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_pos (by decide : (0:Nat) = 0),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup0Check.frozen_eval u i hu hi ⟨h,hh'⟩ j
 · change emb u i (wholeRaw 1 h j)=rrFixedJet u i 1 h (masterMon j).1 (masterMon j).2
   have hh':h<3:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (1:Nat) ≠ 0),if_pos (by decide : (1:Nat) = 1),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup1Check.frozen_eval u i hu hi ⟨h,hh'⟩ j
 · change emb u i (wholeRaw 2 h j)=rrFixedJet u i 2 h (masterMon j).1 (masterMon j).2
   have hh':h<6:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (2:Nat) ≠ 0),if_neg (by decide : (2:Nat) ≠ 1),if_pos (by decide : (2:Nat) = 2),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup2Check.frozen_eval u i hu hi ⟨h,hh'⟩ j
 · change emb u i (wholeRaw 3 h j)=rrFixedJet u i 3 h (masterMon j).1 (masterMon j).2
   have hh':h<6:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (3:Nat) ≠ 0),if_neg (by decide : (3:Nat) ≠ 1),if_neg (by decide : (3:Nat) ≠ 2),if_pos (by decide : (3:Nat) = 3),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup3Check.frozen_eval u i hu hi ⟨h,hh'⟩ j
 · change emb u i (wholeRaw 4 h j)=rrFixedJet u i 4 h (masterMon j).1 (masterMon j).2
   have hh':h<2:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (4:Nat) ≠ 0),if_neg (by decide : (4:Nat) ≠ 1),if_neg (by decide : (4:Nat) ≠ 2),if_neg (by decide : (4:Nat) ≠ 3),if_pos (by decide : (4:Nat) = 4),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup4Check.frozen_eval u i hu hi ⟨h,hh'⟩ j
 · change emb u i (wholeRaw 5 h j)=rrFixedJet u i 5 h (masterMon j).1 (masterMon j).2
   have hh':h<4:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (5:Nat) ≠ 0),if_neg (by decide : (5:Nat) ≠ 1),if_neg (by decide : (5:Nat) ≠ 2),if_neg (by decide : (5:Nat) ≠ 3),if_neg (by decide : (5:Nat) ≠ 4),if_pos (by decide : (5:Nat) = 5),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup5Check.frozen_eval u i hu hi ⟨h,hh'⟩ j
 · change emb u i (wholeRaw 6 h j)=rrFixedJet u i 6 h (masterMon j).1 (masterMon j).2
   have hh':h<8:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (6:Nat) ≠ 0),if_neg (by decide : (6:Nat) ≠ 1),if_neg (by decide : (6:Nat) ≠ 2),if_neg (by decide : (6:Nat) ≠ 3),if_neg (by decide : (6:Nat) ≠ 4),if_neg (by decide : (6:Nat) ≠ 5),if_pos (by decide : (6:Nat) = 6),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup6Check.frozen_eval u i hu hi ⟨h,hh'⟩ j
 · change emb u i (wholeRaw 7 h j)=rrFixedJet u i 7 h (masterMon j).1 (masterMon j).2
   have hh':h<8:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (7:Nat) ≠ 0),if_neg (by decide : (7:Nat) ≠ 1),if_neg (by decide : (7:Nat) ≠ 2),if_neg (by decide : (7:Nat) ≠ 3),if_neg (by decide : (7:Nat) ≠ 4),if_neg (by decide : (7:Nat) ≠ 5),if_neg (by decide : (7:Nat) ≠ 6),if_pos (by decide : (7:Nat) = 7),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup7Check.frozen_eval u i hu hi ⟨h,hh'⟩ j
 · change emb u i (wholeRaw 8 h j)=rrFixedJet u i 8 h (masterMon j).1 (masterMon j).2
   have hh':h<2:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (8:Nat) ≠ 0),if_neg (by decide : (8:Nat) ≠ 1),if_neg (by decide : (8:Nat) ≠ 2),if_neg (by decide : (8:Nat) ≠ 3),if_neg (by decide : (8:Nat) ≠ 4),if_neg (by decide : (8:Nat) ≠ 5),if_neg (by decide : (8:Nat) ≠ 6),if_neg (by decide : (8:Nat) ≠ 7),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterFrozenGroup8Check.frozen_eval u i hu hi ⟨h,hh'⟩ j

lemma actual_selected_frozen_raw_entry (u i:K)(hu:u^3=2)(hi:i^2= -1)(b:RRLabel)(g:Fin 9)(h:Nat)
 (hh:h<rrBlockRows.getD g.val 0)(j:Fin (rrColumnCount (rrN b))):
 emb u i (wholeRaw g.val h (masterIndex b g j))=
 rrChartFixedEntry u i (rrN b) g h (pickedMonomial b j).1 (pickedMonomial b j).2:=by
 rw [wholeRaw_eval u i hu hi g h hh,selected_row_entry]
#print axioms wholeRaw_eval
#print axioms actual_selected_frozen_raw_entry
end RR1296D4B2MasterAllRows

