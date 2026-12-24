import RR1296D4B2MasterAllRows
import RR1296D4B2MasterModSample
namespace RR1296D4B2MasterSourceDenUnits
open Multicubes RR1296D3Bridge RR1296D4B2MasterAllRows RR1296D4B2MasterModSample RR1296D4B2MasterRawSimple RR1296D4B2MasterSelectedColumns
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
lemma group0_den:∀h:Fin 3,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup0.raw h j k).den 100049:=by decide +kernel
lemma group1_den:∀h:Fin 3,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup1.raw h j k).den 100049:=by decide +kernel
lemma group2_den:∀h:Fin 6,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup2.raw h j k).den 100049:=by decide +kernel
lemma group3_den:∀h:Fin 6,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup3.raw h j k).den 100049:=by decide +kernel
lemma group4_den:∀h:Fin 2,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup4.raw h j k).den 100049:=by decide +kernel
lemma group5_den:∀h:Fin 4,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup5.raw h j k).den 100049:=by decide +kernel
lemma group6_den:∀h:Fin 8,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup6.raw h j k).den 100049:=by decide +kernel
lemma group7_den:∀h:Fin 8,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup7.raw h j k).den 100049:=by decide +kernel
lemma group8_den:∀h:Fin 2,∀j:Fin 66,∀k:Fin 6,Nat.Coprime (RR1296D4B2MasterFrozenGroup8.raw h j k).den 100049:=by decide +kernel
lemma wholeRaw_den (g:Fin 9)(h:Nat)(hh:h<rrBlockRows.getD g.val 0)(j:Fin 66)(k:Fin 6):
 Nat.Coprime (wholeRaw g.val h j k).den 100049:=by
 fin_cases g
 · change Nat.Coprime (wholeRaw 0 h j k).den 100049
   have hh':h<3:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_pos (by decide : (0:Nat) = 0),Nat.mod_eq_of_lt hh']
   exact group0_den ⟨h,hh'⟩ j k
 · change Nat.Coprime (wholeRaw 1 h j k).den 100049
   have hh':h<3:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (1:Nat) ≠ 0),if_pos (by decide : (1:Nat) = 1),Nat.mod_eq_of_lt hh']
   exact group1_den ⟨h,hh'⟩ j k
 · change Nat.Coprime (wholeRaw 2 h j k).den 100049
   have hh':h<6:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (2:Nat) ≠ 0),if_neg (by decide : (2:Nat) ≠ 1),if_pos (by decide : (2:Nat) = 2),Nat.mod_eq_of_lt hh']
   exact group2_den ⟨h,hh'⟩ j k
 · change Nat.Coprime (wholeRaw 3 h j k).den 100049
   have hh':h<6:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (3:Nat) ≠ 0),if_neg (by decide : (3:Nat) ≠ 1),if_neg (by decide : (3:Nat) ≠ 2),if_pos (by decide : (3:Nat) = 3),Nat.mod_eq_of_lt hh']
   exact group3_den ⟨h,hh'⟩ j k
 · change Nat.Coprime (wholeRaw 4 h j k).den 100049
   have hh':h<2:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (4:Nat) ≠ 0),if_neg (by decide : (4:Nat) ≠ 1),if_neg (by decide : (4:Nat) ≠ 2),if_neg (by decide : (4:Nat) ≠ 3),if_pos (by decide : (4:Nat) = 4),Nat.mod_eq_of_lt hh']
   exact group4_den ⟨h,hh'⟩ j k
 · change Nat.Coprime (wholeRaw 5 h j k).den 100049
   have hh':h<4:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (5:Nat) ≠ 0),if_neg (by decide : (5:Nat) ≠ 1),if_neg (by decide : (5:Nat) ≠ 2),if_neg (by decide : (5:Nat) ≠ 3),if_neg (by decide : (5:Nat) ≠ 4),if_pos (by decide : (5:Nat) = 5),Nat.mod_eq_of_lt hh']
   exact group5_den ⟨h,hh'⟩ j k
 · change Nat.Coprime (wholeRaw 6 h j k).den 100049
   have hh':h<8:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (6:Nat) ≠ 0),if_neg (by decide : (6:Nat) ≠ 1),if_neg (by decide : (6:Nat) ≠ 2),if_neg (by decide : (6:Nat) ≠ 3),if_neg (by decide : (6:Nat) ≠ 4),if_neg (by decide : (6:Nat) ≠ 5),if_pos (by decide : (6:Nat) = 6),Nat.mod_eq_of_lt hh']
   exact group6_den ⟨h,hh'⟩ j k
 · change Nat.Coprime (wholeRaw 7 h j k).den 100049
   have hh':h<8:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (7:Nat) ≠ 0),if_neg (by decide : (7:Nat) ≠ 1),if_neg (by decide : (7:Nat) ≠ 2),if_neg (by decide : (7:Nat) ≠ 3),if_neg (by decide : (7:Nat) ≠ 4),if_neg (by decide : (7:Nat) ≠ 5),if_neg (by decide : (7:Nat) ≠ 6),if_pos (by decide : (7:Nat) = 7),Nat.mod_eq_of_lt hh']
   exact group7_den ⟨h,hh'⟩ j k
 · change Nat.Coprime (wholeRaw 8 h j k).den 100049
   have hh':h<2:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (8:Nat) ≠ 0),if_neg (by decide : (8:Nat) ≠ 1),if_neg (by decide : (8:Nat) ≠ 2),if_neg (by decide : (8:Nat) ≠ 3),if_neg (by decide : (8:Nat) ≠ 4),if_neg (by decide : (8:Nat) ≠ 5),if_neg (by decide : (8:Nat) ≠ 6),if_neg (by decide : (8:Nat) ≠ 7),Nat.mod_eq_of_lt hh']
   exact group8_den ⟨h,hh'⟩ j k
lemma actual_selected_den (b:RRLabel)(g:Fin 9)(h:Nat)(hh:h<rrBlockRows.getD g.val 0)(j:Fin (rrColumnCount (rrN b)))(k:Fin 6):
 Nat.Coprime (wholeRaw g.val h (masterIndex b g j) k).den 100049:=
 wholeRaw_den g h hh (masterIndex b g j) k
#print axioms wholeRaw_den
#print axioms actual_selected_den
end RR1296D4B2MasterSourceDenUnits

