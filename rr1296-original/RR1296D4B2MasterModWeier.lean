import RR1296D4B2MasterModSample
import RR1296D4B2MasterRawWeier
namespace RR1296D4B2MasterModWeier
open Multicubes RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterFrozenData RR1296D4B2MasterRawSimple RR1296D4B2MasterRawWeier
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def c:Sample:=(42704:Sample)^2*17682/2
def P (r:Bool):Sample:=if r then c else 0
def Q (r:Bool):Sample:=if r then c^2 else -(c^2)
def W (r:Bool)(a:Fin 27):RV 2:=if r then weierX1 a else weierX0 a
def modVec (v:RV 2):Fin 2→Sample:=fun k=>modRaw (v k)
lemma modW0_zero:modVec (W false 0)=![1,0]:=by decide +kernel
lemma modW1_zero:modVec (W true 0)=![1,0]:=by decide +kernel
lemma modW0_step:∀a:Fin 26,modVec (W false a.succ)=rrTwoStep (P false) (Q false) (modVec (W false a.castSucc)):=by decide +kernel
lemma modW1_step:∀a:Fin 26,modVec (W true a.succ)=rrTwoStep (P true) (Q true) (modVec (W true a.castSucc)):=by decide +kernel
lemma modW_zero (r:Bool):modVec (W r 0)=![1,0]:=by
 cases r
 · exact modW0_zero
 · exact modW1_zero
lemma modW_step (r:Bool)(a:Fin 26):modVec (W r a.succ)=rrTwoStep (P r) (Q r) (modVec (W r a.castSucc)):=by
 cases r
 · exact modW0_step a
 · exact modW1_step a
lemma modW_correct (r:Bool)(a:Fin 27):modVec (W r a)=rrTwoIter (P r) (Q r) ![1,0] a.val:=by
 induction a using Fin.induction with
 | zero=>exact modW_zero r
 | succ a ih=>rw [modW_step,ih];rfl
def weierView (r:Bool)(h:Fin 6)(j:Fin 66):Sample:=
 let a:=(masterMon j).1
 let b:=(masterMon j).2
 if (a+b)%3=h.val/2 then
  (2:Sample)^((a+b)/3)*modRaw (W r (weierIndex j) ⟨h.val%2,by omega⟩)
 else 0
lemma view0_exact:∀h:Fin 6,∀j:Fin 66,modRaw (weierRaw false h j)=weierView false h j:=by decide +kernel
lemma view1_exact:∀h:Fin 6,∀j:Fin 66,modRaw (weierRaw true h j)=weierView true h j:=by decide +kernel
lemma weierView_correct (r:Bool)(h:Fin 6)(j:Fin 66):
 weierView r h j=rrWeierstrassComputable 42704 17682 (if r then 3 else 2) h.val (masterMon j).1 (masterMon j).2:=by
 have H:=congrFun (modW_correct r (weierIndex j)) ⟨h.val%2,by omega⟩
 change modRaw (W r (weierIndex j) ⟨h.val%2,by omega⟩)=_ at H
 unfold weierView rrWeierstrassComputable
 dsimp only
 rw [H]
 cases r <;>
  by_cases hh:((masterMon j).1+(masterMon j).2)%3=h.val/2 <;>
  simp [hh,eq_comm,P,Q,c,weierIndex]
 all_goals intro he;exact (hh he.symm).elim
lemma weierRaw_mod (r:Bool)(h:Fin 6)(j:Fin 66):
 modRaw (weierRaw r h j)=rrFixedJet 42704 17682 (if r then 3 else 2) h.val (masterMon j).1 (masterMon j).2:=by
 rw [rrFixedComputable_eq _ _ _ _ _ _ (by omega)]
 cases r
 · rw [view0_exact,weierView_correct];rfl
 · rw [view1_exact,weierView_correct];rfl
#print axioms modW_correct
#print axioms weierRaw_mod
end RR1296D4B2MasterModWeier


