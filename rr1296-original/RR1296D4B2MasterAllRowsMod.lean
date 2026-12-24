import RR1296D4B2MasterAllRows
import RR1296D4B2MasterModWeier
import RR1296D4B2MasterModQuartic
import RR1296D4B2MasterModGroup0
import RR1296D4B2MasterModGroup1
import RR1296D4B2MasterModGroup4
import RR1296D4B2MasterModGroup5
import RR1296D4B2MasterModGroup8
namespace RR1296D4B2MasterAllRowsMod
open Multicubes RR1296D3Bridge RR1296D4B2MasterAllRows RR1296D4B2MasterModSample RR1296D4B2MasterRawSimple RR1296D4B2MasterSelectedColumns
set_option maxHeartbeats 1500000
lemma group2_mod (h:Fin 6)(j:Fin 66):
 modRaw (RR1296D4B2MasterFrozenGroup2.raw h j)=rrFixedJet 42704 17682 2 h.val (masterMon j).1 (masterMon j).2:=by
 rw [RR1296D4B2MasterFrozenGroup2Check.frozen_exact]
 exact RR1296D4B2MasterModWeier.weierRaw_mod false h j
lemma group3_mod (h:Fin 6)(j:Fin 66):
 modRaw (RR1296D4B2MasterFrozenGroup3.raw h j)=rrFixedJet 42704 17682 3 h.val (masterMon j).1 (masterMon j).2:=by
 rw [RR1296D4B2MasterFrozenGroup3Check.frozen_exact]
 exact RR1296D4B2MasterModWeier.weierRaw_mod true h j
lemma group6_mod (h:Fin 8)(j:Fin 66):
 modRaw (RR1296D4B2MasterFrozenGroup6.raw h j)=rrFixedJet 42704 17682 6 h.val (masterMon j).1 (masterMon j).2:=by
 rw [RR1296D4B2MasterFrozenGroup6Check.frozen_exact]
 exact RR1296D4B2MasterModQuartic.quarticRaw_mod false h j
lemma group7_mod (h:Fin 8)(j:Fin 66):
 modRaw (RR1296D4B2MasterFrozenGroup7.raw h j)=rrFixedJet 42704 17682 7 h.val (masterMon j).1 (masterMon j).2:=by
 rw [RR1296D4B2MasterFrozenGroup7Check.frozen_exact]
 exact RR1296D4B2MasterModQuartic.quarticRaw_mod true h j
lemma wholeRaw_mod (g:Fin 9)(h:Nat)(hh:h<rrBlockRows.getD g.val 0)(j:Fin 66):
 modRaw (wholeRaw g.val h j)=rrFixedJet 42704 17682 g.val h (masterMon j).1 (masterMon j).2:=by
 fin_cases g
 · change modRaw (wholeRaw 0 h j)=rrFixedJet 42704 17682 0 h (masterMon j).1 (masterMon j).2
   have hh':h<3:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_pos (by decide : (0:Nat) = 0),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterModGroup0.actual_mod_jet ⟨h,hh'⟩ j
 · change modRaw (wholeRaw 1 h j)=rrFixedJet 42704 17682 1 h (masterMon j).1 (masterMon j).2
   have hh':h<3:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (1:Nat) ≠ 0),if_pos (by decide : (1:Nat) = 1),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterModGroup1.actual_mod_jet ⟨h,hh'⟩ j
 · change modRaw (wholeRaw 2 h j)=rrFixedJet 42704 17682 2 h (masterMon j).1 (masterMon j).2
   have hh':h<6:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (2:Nat) ≠ 0),if_neg (by decide : (2:Nat) ≠ 1),if_pos (by decide : (2:Nat) = 2),Nat.mod_eq_of_lt hh']
   exact group2_mod ⟨h,hh'⟩ j
 · change modRaw (wholeRaw 3 h j)=rrFixedJet 42704 17682 3 h (masterMon j).1 (masterMon j).2
   have hh':h<6:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (3:Nat) ≠ 0),if_neg (by decide : (3:Nat) ≠ 1),if_neg (by decide : (3:Nat) ≠ 2),if_pos (by decide : (3:Nat) = 3),Nat.mod_eq_of_lt hh']
   exact group3_mod ⟨h,hh'⟩ j
 · change modRaw (wholeRaw 4 h j)=rrFixedJet 42704 17682 4 h (masterMon j).1 (masterMon j).2
   have hh':h<2:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (4:Nat) ≠ 0),if_neg (by decide : (4:Nat) ≠ 1),if_neg (by decide : (4:Nat) ≠ 2),if_neg (by decide : (4:Nat) ≠ 3),if_pos (by decide : (4:Nat) = 4),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterModGroup4.actual_mod_jet ⟨h,hh'⟩ j
 · change modRaw (wholeRaw 5 h j)=rrFixedJet 42704 17682 5 h (masterMon j).1 (masterMon j).2
   have hh':h<4:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (5:Nat) ≠ 0),if_neg (by decide : (5:Nat) ≠ 1),if_neg (by decide : (5:Nat) ≠ 2),if_neg (by decide : (5:Nat) ≠ 3),if_neg (by decide : (5:Nat) ≠ 4),if_pos (by decide : (5:Nat) = 5),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterModGroup5.actual_mod_jet ⟨h,hh'⟩ j
 · change modRaw (wholeRaw 6 h j)=rrFixedJet 42704 17682 6 h (masterMon j).1 (masterMon j).2
   have hh':h<8:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (6:Nat) ≠ 0),if_neg (by decide : (6:Nat) ≠ 1),if_neg (by decide : (6:Nat) ≠ 2),if_neg (by decide : (6:Nat) ≠ 3),if_neg (by decide : (6:Nat) ≠ 4),if_neg (by decide : (6:Nat) ≠ 5),if_pos (by decide : (6:Nat) = 6),Nat.mod_eq_of_lt hh']
   exact group6_mod ⟨h,hh'⟩ j
 · change modRaw (wholeRaw 7 h j)=rrFixedJet 42704 17682 7 h (masterMon j).1 (masterMon j).2
   have hh':h<8:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (7:Nat) ≠ 0),if_neg (by decide : (7:Nat) ≠ 1),if_neg (by decide : (7:Nat) ≠ 2),if_neg (by decide : (7:Nat) ≠ 3),if_neg (by decide : (7:Nat) ≠ 4),if_neg (by decide : (7:Nat) ≠ 5),if_neg (by decide : (7:Nat) ≠ 6),if_pos (by decide : (7:Nat) = 7),Nat.mod_eq_of_lt hh']
   exact group7_mod ⟨h,hh'⟩ j
 · change modRaw (wholeRaw 8 h j)=rrFixedJet 42704 17682 8 h (masterMon j).1 (masterMon j).2
   have hh':h<2:=by simpa [rrBlockRows] using hh
   simp only [wholeRaw,if_neg (by decide : (8:Nat) ≠ 0),if_neg (by decide : (8:Nat) ≠ 1),if_neg (by decide : (8:Nat) ≠ 2),if_neg (by decide : (8:Nat) ≠ 3),if_neg (by decide : (8:Nat) ≠ 4),if_neg (by decide : (8:Nat) ≠ 5),if_neg (by decide : (8:Nat) ≠ 6),if_neg (by decide : (8:Nat) ≠ 7),Nat.mod_eq_of_lt hh']
   exact RR1296D4B2MasterModGroup8.actual_mod_jet ⟨h,hh'⟩ j
lemma actual_selected_frozen_mod_C (b:RRLabel)(g:Fin 9)(h:Nat)(hh:h<rrBlockRows.getD g.val 0)(j:Fin (rrColumnCount (rrN b))):
 modRaw (wholeRaw g.val h (masterIndex b g j))=
 rrChartFixedEntry (42704:Sample) 17682 (rrN b) g h (pickedMonomial b j).1 (pickedMonomial b j).2:=by
 rw [wholeRaw_mod g h hh,selected_row_entry]
#print axioms wholeRaw_mod
#print axioms actual_selected_frozen_mod_C
end RR1296D4B2MasterAllRowsMod

