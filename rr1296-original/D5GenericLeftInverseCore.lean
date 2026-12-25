import D5GenericFixedCore
namespace D5GenericLeftInverseCore
open D5GenericFixedCore D5FixedCoreBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def leftNum (T:Table)(r c h:Nat)(p:Nat×Nat):Int :=
 T.adj r p.1 p.2*T.f p.1 (T.piv c) (other p.2 h)*fac p.2 (other p.2 h)
def leftInt (T:Table)(r c h:Nat):Int :=
 (pairs T.M).foldl (fun a p=>a+leftNum T r c h p) 0
def checkLeftRow (T:Table)(r:Nat):Bool :=
 (List.range T.M).all fun c=>(List.range 6).all fun h=>
 leftInt T r c h==(if r=c ∧ h=0 then (T.D:Int) else 0)
def leftRat (T:Table)(r c h:Nat)(p:Nat×Nat):Rat :=
 sourceInv T r p.1 p.2*raw T p.1 (T.piv c) (other p.2 h)*(fac p.2 (other p.2 h):Rat)
theorem term_left_eq (a b fac:Int)(w D:Nat)(hw:w≠0):
 ((a:Rat)*(w:Rat)/(D:Rat))*((b:Rat)/(w:Rat))*(fac:Rat)=((a*b*fac:Int):Rat)/(D:Rat) := by
 calc
   _ = ((((a:Rat)*(w:Rat)/(D:Rat))/(w:Rat))*(b:Rat))*(fac:Rat) := by
     simp [Rat.div_def,Rat.mul_assoc,rat_mul_left_comm,Rat.mul_comm]
   _ = ((a:Rat)/(D:Rat))*(b:Rat)*(fac:Rat) := by rw [ratio_cancel a w D hw]
   _ = _ := by simp [Rat.div_def,Rat.intCast_mul,Rat.mul_assoc,rat_mul_left_comm,Rat.mul_comm]
theorem left_rat (T:Table)(H:Checked T)(J:∀r<T.M,checkLeftRow T r=true)(r c h:Nat)
 (hr:r<T.M)(hc:c<T.M)(hh:h<6):
 (pairs T.M).foldl (fun a p=>a+leftRat T r c h p) 0=(if r=c ∧ h=0 then 1 else 0) := by
 have A:=(List.all_eq_true.mp (J r hr)) c (List.mem_range.mpr hc)
 have B:=(List.all_eq_true.mp A) h (List.mem_range.mpr hh)
 have I:leftInt T r c h=(if r=c ∧ h=0 then (T.D:Int) else 0):=by simpa only [beq_iff_eq] using B
 rw [D5PinnedSelectedPivotCore.foldl_rat_num (pairs T.M) (leftNum T r c h)
   (leftRat T r c h) (T.D:Rat)]
 · change (leftInt T r c h:Rat)/(T.D:Rat)=_
   rw [I]
   by_cases E:r=c ∧ h=0
   · have Pos:=Dpos T H
     have Nz:(T.D:Rat)≠0:=by
       intro hz
       exact Nat.ne_of_gt Pos (Rat.natCast_eq_zero_iff.mp hz)
     have Self:(T.D:Rat)/(T.D:Rat)=1:=by rw [Rat.div_def,Rat.mul_comm,Rat.inv_mul_cancel _ Nz]
     simpa [E,Rat.intCast_natCast] using Self
   · simp [E,Rat.div_def]
 · intro p hp
   exact term_left_eq _ _ _ _ _ (Nat.ne_of_gt (dpos T H p.1 (pair_bounds hp).1))
theorem left_fin (T:Table)(H:Checked T)(J:∀r<T.M,checkLeftRow T r=true)(r c:Fin T.M)(h:Fin 6):
 (List.finRange T.M).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
    z+(if lane i.val v.val=h.val then sourceInv T r.val j.val i.val*raw T j.val (T.piv c.val) v.val*(fac i.val v.val:Rat) else 0)) 0) 0) 0
  =(if r=c ∧ h.val=0 then 1 else 0) := by
 rw [dense_to_fin T.M h.val h.isLt (fun j i v=>sourceInv T r.val j i*raw T j (T.piv c.val) v*(fac i v:Rat))]
 have E:r.val=c.val ↔ r=c:=Fin.val_inj
 simpa only [E,leftRat] using left_rat T H J r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms term_left_eq
#print axioms left_rat
#print axioms left_fin
end D5GenericLeftInverseCore
