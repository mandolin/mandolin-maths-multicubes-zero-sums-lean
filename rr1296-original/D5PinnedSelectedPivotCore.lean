import D5PinnedSelectedBindingCore
namespace D5PinnedSelectedPivotCore
open D5PinnedSelectedBindingCore D5FixedCoreBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem foldl_rat_num {α:Type}(xs:List α)(v:α→Int)(y:α→Rat)(d:Rat)
  (hy:∀x∈xs,y x=(v x:Rat)/d):
 xs.foldl (fun z x=>z+y x) 0=((xs.foldl (fun z x=>z+v x) (0:Int):Int):Rat)/d := by
 rw [foldl_int_sum,foldl_rat_sum,Int.zero_add,Rat.zero_add]
 rw [List.map_congr_left hy,sum_rat_div]
#print axioms foldl_rat_num

def adj3:Array (Array Int):=#[#[2,(-1),1],#[(-1),2,1],#[(-1),(-1),1]]
def det3:Nat:=3
def pcol3(j:Nat):Nat := D5FullFixedLabel3.get D5FullFixedLabel3.piv j
def rawA3(r j:Nat):Int := D5FullFixedLabel3.f r (pcol3 j) 0
def invA3(j c:Nat):Int := D5FullFixedLabel3.get (D5FullFixedLabel3.get adj3 j) c
def checkBounds3:Bool := (List.range 3).all (fun j=>pcol3 j<27)
def checkScalar3:Bool :=
 (List.range 3).all fun r=>(List.range 3).all fun j=>
  (List.range 5).all fun i=>D5FullFixedLabel3.f r (pcol3 j) (i+1)==0
def checkPositive3:Bool := (det3>0) && (List.range 3).all (fun r=>D5FullFixedLabel3.den r>0)
def intProduct3(r c:Nat):Int :=
 (List.range 3).foldl (fun z j=>z+rawA3 r j*(D5FullFixedLabel3.den c:Int)*invA3 j c) 0
def checkInverse3:Bool :=
 (List.range 3).all fun r=>(List.range 3).all fun c=>
   intProduct3 r c==(if r=c then ((D5FullFixedLabel3.den r*det3:Nat):Int) else 0)
theorem actual_bounds3:checkBounds3=true := by decide
theorem actual_scalar3:checkScalar3=true := by decide
theorem actual_positive3:checkPositive3=true := by decide
theorem actual_inverse3:checkInverse3=true := by decide
theorem pcol_bound3(j:Nat)(hj:j<3):pcol3 j<27:=by
 have H:=(List.all_eq_true.mp actual_bounds3) j (List.mem_range.mpr hj)
 simpa using H
theorem pivot_lane_zero3(r j h:Nat)(hr:r<3)(hj:j<3)(hh:0<h)(hh':h<6):
 srcRaw 3 r (pcol3 j) h=0 := by
 have H:=(List.all_eq_true.mp actual_scalar3) r (List.mem_range.mpr hr)
 have J:=(List.all_eq_true.mp H) j (List.mem_range.mpr hj)
 have I:=(List.all_eq_true.mp J) (h-1) (List.mem_range.mpr (by omega))
 have E : D5FullFixedLabel3.f r (pcol3 j) h=0 := by
   have L:h-1+1=h := by omega
   rw [L] at I
   simpa only [beq_iff_eq] using I
 rw [srcRaw_eq3 r (pcol3 j) h hr (pcol_bound3 j hj) hh',E]
 simp [Rat.div_def]
theorem det_positive3:det3>0 := by
 have H:=actual_positive3
 simp only [checkPositive3,Bool.and_eq_true,decide_eq_true_eq] at H
 exact H.1
theorem den_positive3(r:Nat)(hr:r<3):D5FullFixedLabel3.den r>0 := by
 have H:=actual_positive3
 simp only [checkPositive3,Bool.and_eq_true,decide_eq_true_eq] at H
 simpa using (List.all_eq_true.mp H.2) r (List.mem_range.mpr hr)
def sourceInv3(j c:Nat):Rat :=
 (invA3 j c:Rat)*(D5FullFixedLabel3.den c:Rat)/(det3:Rat)
def sourcePivot3(r j:Nat):Rat := srcRaw 3 r (pcol3 j) 0
def inverseProduct3(r c:Nat):Rat :=
 (List.range 3).foldl (fun z j=>z+sourcePivot3 r j*sourceInv3 j c) 0
theorem intProduct_eq3(r c:Nat)(hr:r<3)(hc:c<3):
 intProduct3 r c=(if r=c then ((D5FullFixedLabel3.den r*det3:Nat):Int) else 0) := by
 have H:=(List.all_eq_true.mp actual_inverse3) r (List.mem_range.mpr hr)
 simpa only [beq_iff_eq] using (List.all_eq_true.mp H) c (List.mem_range.mpr hc)
theorem source_right_inverse3(r c:Nat)(hr:r<3)(hc:c<3):
 inverseProduct3 r c=(if r=c then 1 else 0) := by
 unfold inverseProduct3
 rw [foldl_rat_num (List.range 3) (fun j=>rawA3 r j*(D5FullFixedLabel3.den c:Int)*invA3 j c)
    (fun j=>sourcePivot3 r j*sourceInv3 j c) ((D5FullFixedLabel3.den r*det3:Nat):Rat)]
 · change (intProduct3 r c:Rat)/((D5FullFixedLabel3.den r*det3:Nat):Rat)=_
   rw [intProduct_eq3 r c hr hc]
   by_cases E:r=c
   · subst c
     have H : (D5FullFixedLabel3.den r*det3:Nat)>0 := Nat.mul_pos (den_positive3 r hr) det_positive3
     have Hnz : ((D5FullFixedLabel3.den r*det3:Nat):Rat)≠0 := by
       intro hz
       exact (Nat.ne_of_gt H) (Rat.natCast_eq_zero_iff.mp hz)
     have Hself : ((D5FullFixedLabel3.den r*det3:Nat):Rat)/((D5FullFixedLabel3.den r*det3:Nat):Rat)=1 := by
       rw [Rat.div_def,Rat.mul_comm,Rat.inv_mul_cancel _ Hnz]
     simpa [Rat.intCast_natCast] using Hself
   · simp [E,Rat.div_def]
 · intro j hj
   unfold sourcePivot3 sourceInv3 rawA3
   rw [srcRaw_eq3 r (pcol3 j) 0 hr (pcol_bound3 j (List.mem_range.mp hj)) (by decide)]
   have H := term_eq (D5FullFixedLabel3.f r (pcol3 j) 0) (invA3 j c) 1 (D5FullFixedLabel3.den c) (D5FullFixedLabel3.den r) det3
   simpa only [Rat.intCast_ofNat,Rat.mul_one,Int.mul_one] using H
#print axioms actual_bounds3
#print axioms actual_scalar3
#print axioms actual_positive3
#print axioms actual_inverse3
#print axioms pcol_bound3
#print axioms pivot_lane_zero3
#print axioms det_positive3
#print axioms den_positive3
#print axioms intProduct_eq3
#print axioms source_right_inverse3

def adj4:Array (Array Int):=#[#[1,0,1],#[1,(-1),2],#[1,(-1),1]]
def det4:Nat:=1
def pcol4(j:Nat):Nat := D5FullFixedLabel4.get D5FullFixedLabel4.piv j
def rawA4(r j:Nat):Int := D5FullFixedLabel4.f r (pcol4 j) 0
def invA4(j c:Nat):Int := D5FullFixedLabel4.get (D5FullFixedLabel4.get adj4 j) c
def checkBounds4:Bool := (List.range 3).all (fun j=>pcol4 j<27)
def checkScalar4:Bool :=
 (List.range 3).all fun r=>(List.range 3).all fun j=>
  (List.range 5).all fun i=>D5FullFixedLabel4.f r (pcol4 j) (i+1)==0
def checkPositive4:Bool := (det4>0) && (List.range 3).all (fun r=>D5FullFixedLabel4.den r>0)
def intProduct4(r c:Nat):Int :=
 (List.range 3).foldl (fun z j=>z+rawA4 r j*(D5FullFixedLabel4.den c:Int)*invA4 j c) 0
def checkInverse4:Bool :=
 (List.range 3).all fun r=>(List.range 3).all fun c=>
   intProduct4 r c==(if r=c then ((D5FullFixedLabel4.den r*det4:Nat):Int) else 0)
theorem actual_bounds4:checkBounds4=true := by decide
theorem actual_scalar4:checkScalar4=true := by decide
theorem actual_positive4:checkPositive4=true := by decide
theorem actual_inverse4:checkInverse4=true := by decide
theorem pcol_bound4(j:Nat)(hj:j<3):pcol4 j<27:=by
 have H:=(List.all_eq_true.mp actual_bounds4) j (List.mem_range.mpr hj)
 simpa using H
theorem pivot_lane_zero4(r j h:Nat)(hr:r<3)(hj:j<3)(hh:0<h)(hh':h<6):
 srcRaw 4 r (pcol4 j) h=0 := by
 have H:=(List.all_eq_true.mp actual_scalar4) r (List.mem_range.mpr hr)
 have J:=(List.all_eq_true.mp H) j (List.mem_range.mpr hj)
 have I:=(List.all_eq_true.mp J) (h-1) (List.mem_range.mpr (by omega))
 have E : D5FullFixedLabel4.f r (pcol4 j) h=0 := by
   have L:h-1+1=h := by omega
   rw [L] at I
   simpa only [beq_iff_eq] using I
 rw [srcRaw_eq4 r (pcol4 j) h hr (pcol_bound4 j hj) hh',E]
 simp [Rat.div_def]
theorem det_positive4:det4>0 := by
 have H:=actual_positive4
 simp only [checkPositive4,Bool.and_eq_true,decide_eq_true_eq] at H
 exact H.1
theorem den_positive4(r:Nat)(hr:r<3):D5FullFixedLabel4.den r>0 := by
 have H:=actual_positive4
 simp only [checkPositive4,Bool.and_eq_true,decide_eq_true_eq] at H
 simpa using (List.all_eq_true.mp H.2) r (List.mem_range.mpr hr)
def sourceInv4(j c:Nat):Rat :=
 (invA4 j c:Rat)*(D5FullFixedLabel4.den c:Rat)/(det4:Rat)
def sourcePivot4(r j:Nat):Rat := srcRaw 4 r (pcol4 j) 0
def inverseProduct4(r c:Nat):Rat :=
 (List.range 3).foldl (fun z j=>z+sourcePivot4 r j*sourceInv4 j c) 0
theorem intProduct_eq4(r c:Nat)(hr:r<3)(hc:c<3):
 intProduct4 r c=(if r=c then ((D5FullFixedLabel4.den r*det4:Nat):Int) else 0) := by
 have H:=(List.all_eq_true.mp actual_inverse4) r (List.mem_range.mpr hr)
 simpa only [beq_iff_eq] using (List.all_eq_true.mp H) c (List.mem_range.mpr hc)
theorem source_right_inverse4(r c:Nat)(hr:r<3)(hc:c<3):
 inverseProduct4 r c=(if r=c then 1 else 0) := by
 unfold inverseProduct4
 rw [foldl_rat_num (List.range 3) (fun j=>rawA4 r j*(D5FullFixedLabel4.den c:Int)*invA4 j c)
    (fun j=>sourcePivot4 r j*sourceInv4 j c) ((D5FullFixedLabel4.den r*det4:Nat):Rat)]
 · change (intProduct4 r c:Rat)/((D5FullFixedLabel4.den r*det4:Nat):Rat)=_
   rw [intProduct_eq4 r c hr hc]
   by_cases E:r=c
   · subst c
     have H : (D5FullFixedLabel4.den r*det4:Nat)>0 := Nat.mul_pos (den_positive4 r hr) det_positive4
     have Hnz : ((D5FullFixedLabel4.den r*det4:Nat):Rat)≠0 := by
       intro hz
       exact (Nat.ne_of_gt H) (Rat.natCast_eq_zero_iff.mp hz)
     have Hself : ((D5FullFixedLabel4.den r*det4:Nat):Rat)/((D5FullFixedLabel4.den r*det4:Nat):Rat)=1 := by
       rw [Rat.div_def,Rat.mul_comm,Rat.inv_mul_cancel _ Hnz]
     simpa [Rat.intCast_natCast] using Hself
   · simp [E,Rat.div_def]
 · intro j hj
   unfold sourcePivot4 sourceInv4 rawA4
   rw [srcRaw_eq4 r (pcol4 j) 0 hr (pcol_bound4 j (List.mem_range.mp hj)) (by decide)]
   have H := term_eq (D5FullFixedLabel4.f r (pcol4 j) 0) (invA4 j c) 1 (D5FullFixedLabel4.den c) (D5FullFixedLabel4.den r) det4
   simpa only [Rat.intCast_ofNat,Rat.mul_one,Int.mul_one] using H
#print axioms actual_bounds4
#print axioms actual_scalar4
#print axioms actual_positive4
#print axioms actual_inverse4
#print axioms pcol_bound4
#print axioms pivot_lane_zero4
#print axioms det_positive4
#print axioms den_positive4
#print axioms intProduct_eq4
#print axioms source_right_inverse4

def adj5:Array (Array Int):=#[#[6,0,4,4,2,0],#[0,0,(-4),8,4,0],#[0,0,(-4),(-4),4,0],#[(-6),0,4,(-8),2,0],#[0,6,0,0,0,6],#[0,(-6),0,0,0,6]]
def det5:Nat:=12
def pcol5(j:Nat):Nat := D5FullFixedLabel5.get D5FullFixedLabel5.piv j
def rawA5(r j:Nat):Int := D5FullFixedLabel5.f r (pcol5 j) 0
def invA5(j c:Nat):Int := D5FullFixedLabel5.get (D5FullFixedLabel5.get adj5 j) c
def checkBounds5:Bool := (List.range 6).all (fun j=>pcol5 j<30)
def checkScalar5:Bool :=
 (List.range 6).all fun r=>(List.range 6).all fun j=>
  (List.range 5).all fun i=>D5FullFixedLabel5.f r (pcol5 j) (i+1)==0
def checkPositive5:Bool := (det5>0) && (List.range 6).all (fun r=>D5FullFixedLabel5.den r>0)
def intProduct5(r c:Nat):Int :=
 (List.range 6).foldl (fun z j=>z+rawA5 r j*(D5FullFixedLabel5.den c:Int)*invA5 j c) 0
def checkInverse5:Bool :=
 (List.range 6).all fun r=>(List.range 6).all fun c=>
   intProduct5 r c==(if r=c then ((D5FullFixedLabel5.den r*det5:Nat):Int) else 0)
theorem actual_bounds5:checkBounds5=true := by decide
theorem actual_scalar5:checkScalar5=true := by decide
theorem actual_positive5:checkPositive5=true := by decide
theorem actual_inverse5:checkInverse5=true := by decide
theorem pcol_bound5(j:Nat)(hj:j<6):pcol5 j<30:=by
 have H:=(List.all_eq_true.mp actual_bounds5) j (List.mem_range.mpr hj)
 simpa using H
theorem pivot_lane_zero5(r j h:Nat)(hr:r<6)(hj:j<6)(hh:0<h)(hh':h<6):
 srcRaw 5 r (pcol5 j) h=0 := by
 have H:=(List.all_eq_true.mp actual_scalar5) r (List.mem_range.mpr hr)
 have J:=(List.all_eq_true.mp H) j (List.mem_range.mpr hj)
 have I:=(List.all_eq_true.mp J) (h-1) (List.mem_range.mpr (by omega))
 have E : D5FullFixedLabel5.f r (pcol5 j) h=0 := by
   have L:h-1+1=h := by omega
   rw [L] at I
   simpa only [beq_iff_eq] using I
 rw [srcRaw_eq5 r (pcol5 j) h hr (pcol_bound5 j hj) hh',E]
 simp [Rat.div_def]
theorem det_positive5:det5>0 := by
 have H:=actual_positive5
 simp only [checkPositive5,Bool.and_eq_true,decide_eq_true_eq] at H
 exact H.1
theorem den_positive5(r:Nat)(hr:r<6):D5FullFixedLabel5.den r>0 := by
 have H:=actual_positive5
 simp only [checkPositive5,Bool.and_eq_true,decide_eq_true_eq] at H
 simpa using (List.all_eq_true.mp H.2) r (List.mem_range.mpr hr)
def sourceInv5(j c:Nat):Rat :=
 (invA5 j c:Rat)*(D5FullFixedLabel5.den c:Rat)/(det5:Rat)
def sourcePivot5(r j:Nat):Rat := srcRaw 5 r (pcol5 j) 0
def inverseProduct5(r c:Nat):Rat :=
 (List.range 6).foldl (fun z j=>z+sourcePivot5 r j*sourceInv5 j c) 0
theorem intProduct_eq5(r c:Nat)(hr:r<6)(hc:c<6):
 intProduct5 r c=(if r=c then ((D5FullFixedLabel5.den r*det5:Nat):Int) else 0) := by
 have H:=(List.all_eq_true.mp actual_inverse5) r (List.mem_range.mpr hr)
 simpa only [beq_iff_eq] using (List.all_eq_true.mp H) c (List.mem_range.mpr hc)
theorem source_right_inverse5(r c:Nat)(hr:r<6)(hc:c<6):
 inverseProduct5 r c=(if r=c then 1 else 0) := by
 unfold inverseProduct5
 rw [foldl_rat_num (List.range 6) (fun j=>rawA5 r j*(D5FullFixedLabel5.den c:Int)*invA5 j c)
    (fun j=>sourcePivot5 r j*sourceInv5 j c) ((D5FullFixedLabel5.den r*det5:Nat):Rat)]
 · change (intProduct5 r c:Rat)/((D5FullFixedLabel5.den r*det5:Nat):Rat)=_
   rw [intProduct_eq5 r c hr hc]
   by_cases E:r=c
   · subst c
     have H : (D5FullFixedLabel5.den r*det5:Nat)>0 := Nat.mul_pos (den_positive5 r hr) det_positive5
     have Hnz : ((D5FullFixedLabel5.den r*det5:Nat):Rat)≠0 := by
       intro hz
       exact (Nat.ne_of_gt H) (Rat.natCast_eq_zero_iff.mp hz)
     have Hself : ((D5FullFixedLabel5.den r*det5:Nat):Rat)/((D5FullFixedLabel5.den r*det5:Nat):Rat)=1 := by
       rw [Rat.div_def,Rat.mul_comm,Rat.inv_mul_cancel _ Hnz]
     simpa [Rat.intCast_natCast] using Hself
   · simp [E,Rat.div_def]
 · intro j hj
   unfold sourcePivot5 sourceInv5 rawA5
   rw [srcRaw_eq5 r (pcol5 j) 0 hr (pcol_bound5 j (List.mem_range.mp hj)) (by decide)]
   have H := term_eq (D5FullFixedLabel5.f r (pcol5 j) 0) (invA5 j c) 1 (D5FullFixedLabel5.den c) (D5FullFixedLabel5.den r) det5
   simpa only [Rat.intCast_ofNat,Rat.mul_one,Int.mul_one] using H
#print axioms actual_bounds5
#print axioms actual_scalar5
#print axioms actual_positive5
#print axioms actual_inverse5
#print axioms pcol_bound5
#print axioms pivot_lane_zero5
#print axioms det_positive5
#print axioms den_positive5
#print axioms intProduct_eq5
#print axioms source_right_inverse5

def adj81:Array (Array Int):=#[#[16,0,0],#[0,16,0],#[0,0,16]]
def det81:Nat:=64
def pcol81(j:Nat):Nat := D5FullFixedLabel81.get D5FullFixedLabel81.piv j
def rawA81(r j:Nat):Int := D5FullFixedLabel81.f r (pcol81 j) 0
def invA81(j c:Nat):Int := D5FullFixedLabel81.get (D5FullFixedLabel81.get adj81 j) c
def checkBounds81:Bool := (List.range 3).all (fun j=>pcol81 j<27)
def checkScalar81:Bool :=
 (List.range 3).all fun r=>(List.range 3).all fun j=>
  (List.range 5).all fun i=>D5FullFixedLabel81.f r (pcol81 j) (i+1)==0
def checkPositive81:Bool := (det81>0) && (List.range 3).all (fun r=>D5FullFixedLabel81.den r>0)
def intProduct81(r c:Nat):Int :=
 (List.range 3).foldl (fun z j=>z+rawA81 r j*(D5FullFixedLabel81.den c:Int)*invA81 j c) 0
def checkInverse81:Bool :=
 (List.range 3).all fun r=>(List.range 3).all fun c=>
   intProduct81 r c==(if r=c then ((D5FullFixedLabel81.den r*det81:Nat):Int) else 0)
theorem actual_bounds81:checkBounds81=true := by decide
theorem actual_scalar81:checkScalar81=true := by decide
theorem actual_positive81:checkPositive81=true := by decide
theorem actual_inverse81:checkInverse81=true := by decide
theorem pcol_bound81(j:Nat)(hj:j<3):pcol81 j<27:=by
 have H:=(List.all_eq_true.mp actual_bounds81) j (List.mem_range.mpr hj)
 simpa using H
theorem pivot_lane_zero81(r j h:Nat)(hr:r<3)(hj:j<3)(hh:0<h)(hh':h<6):
 srcRaw 81 r (pcol81 j) h=0 := by
 have H:=(List.all_eq_true.mp actual_scalar81) r (List.mem_range.mpr hr)
 have J:=(List.all_eq_true.mp H) j (List.mem_range.mpr hj)
 have I:=(List.all_eq_true.mp J) (h-1) (List.mem_range.mpr (by omega))
 have E : D5FullFixedLabel81.f r (pcol81 j) h=0 := by
   have L:h-1+1=h := by omega
   rw [L] at I
   simpa only [beq_iff_eq] using I
 rw [srcRaw_eq81 r (pcol81 j) h hr (pcol_bound81 j hj) hh',E]
 simp [Rat.div_def]
theorem det_positive81:det81>0 := by
 have H:=actual_positive81
 simp only [checkPositive81,Bool.and_eq_true,decide_eq_true_eq] at H
 exact H.1
theorem den_positive81(r:Nat)(hr:r<3):D5FullFixedLabel81.den r>0 := by
 have H:=actual_positive81
 simp only [checkPositive81,Bool.and_eq_true,decide_eq_true_eq] at H
 simpa using (List.all_eq_true.mp H.2) r (List.mem_range.mpr hr)
def sourceInv81(j c:Nat):Rat :=
 (invA81 j c:Rat)*(D5FullFixedLabel81.den c:Rat)/(det81:Rat)
def sourcePivot81(r j:Nat):Rat := srcRaw 81 r (pcol81 j) 0
def inverseProduct81(r c:Nat):Rat :=
 (List.range 3).foldl (fun z j=>z+sourcePivot81 r j*sourceInv81 j c) 0
theorem intProduct_eq81(r c:Nat)(hr:r<3)(hc:c<3):
 intProduct81 r c=(if r=c then ((D5FullFixedLabel81.den r*det81:Nat):Int) else 0) := by
 have H:=(List.all_eq_true.mp actual_inverse81) r (List.mem_range.mpr hr)
 simpa only [beq_iff_eq] using (List.all_eq_true.mp H) c (List.mem_range.mpr hc)
theorem source_right_inverse81(r c:Nat)(hr:r<3)(hc:c<3):
 inverseProduct81 r c=(if r=c then 1 else 0) := by
 unfold inverseProduct81
 rw [foldl_rat_num (List.range 3) (fun j=>rawA81 r j*(D5FullFixedLabel81.den c:Int)*invA81 j c)
    (fun j=>sourcePivot81 r j*sourceInv81 j c) ((D5FullFixedLabel81.den r*det81:Nat):Rat)]
 · change (intProduct81 r c:Rat)/((D5FullFixedLabel81.den r*det81:Nat):Rat)=_
   rw [intProduct_eq81 r c hr hc]
   by_cases E:r=c
   · subst c
     have H : (D5FullFixedLabel81.den r*det81:Nat)>0 := Nat.mul_pos (den_positive81 r hr) det_positive81
     have Hnz : ((D5FullFixedLabel81.den r*det81:Nat):Rat)≠0 := by
       intro hz
       exact (Nat.ne_of_gt H) (Rat.natCast_eq_zero_iff.mp hz)
     have Hself : ((D5FullFixedLabel81.den r*det81:Nat):Rat)/((D5FullFixedLabel81.den r*det81:Nat):Rat)=1 := by
       rw [Rat.div_def,Rat.mul_comm,Rat.inv_mul_cancel _ Hnz]
     simpa [Rat.intCast_natCast] using Hself
   · simp [E,Rat.div_def]
 · intro j hj
   unfold sourcePivot81 sourceInv81 rawA81
   rw [srcRaw_eq81 r (pcol81 j) 0 hr (pcol_bound81 j (List.mem_range.mp hj)) (by decide)]
   have H := term_eq (D5FullFixedLabel81.f r (pcol81 j) 0) (invA81 j c) 1 (D5FullFixedLabel81.den c) (D5FullFixedLabel81.den r) det81
   simpa only [Rat.intCast_ofNat,Rat.mul_one,Int.mul_one] using H
#print axioms actual_bounds81
#print axioms actual_scalar81
#print axioms actual_positive81
#print axioms actual_inverse81
#print axioms pcol_bound81
#print axioms pivot_lane_zero81
#print axioms det_positive81
#print axioms den_positive81
#print axioms intProduct_eq81
#print axioms source_right_inverse81

def adj162:Array (Array Int):=#[#[0,0,16],#[0,16,0],#[16,0,0]]
def det162:Nat:=64
def pcol162(j:Nat):Nat := D5FullFixedLabel162.get D5FullFixedLabel162.piv j
def rawA162(r j:Nat):Int := D5FullFixedLabel162.f r (pcol162 j) 0
def invA162(j c:Nat):Int := D5FullFixedLabel162.get (D5FullFixedLabel162.get adj162 j) c
def checkBounds162:Bool := (List.range 3).all (fun j=>pcol162 j<27)
def checkScalar162:Bool :=
 (List.range 3).all fun r=>(List.range 3).all fun j=>
  (List.range 5).all fun i=>D5FullFixedLabel162.f r (pcol162 j) (i+1)==0
def checkPositive162:Bool := (det162>0) && (List.range 3).all (fun r=>D5FullFixedLabel162.den r>0)
def intProduct162(r c:Nat):Int :=
 (List.range 3).foldl (fun z j=>z+rawA162 r j*(D5FullFixedLabel162.den c:Int)*invA162 j c) 0
def checkInverse162:Bool :=
 (List.range 3).all fun r=>(List.range 3).all fun c=>
   intProduct162 r c==(if r=c then ((D5FullFixedLabel162.den r*det162:Nat):Int) else 0)
theorem actual_bounds162:checkBounds162=true := by decide
theorem actual_scalar162:checkScalar162=true := by decide
theorem actual_positive162:checkPositive162=true := by decide
theorem actual_inverse162:checkInverse162=true := by decide
theorem pcol_bound162(j:Nat)(hj:j<3):pcol162 j<27:=by
 have H:=(List.all_eq_true.mp actual_bounds162) j (List.mem_range.mpr hj)
 simpa using H
theorem pivot_lane_zero162(r j h:Nat)(hr:r<3)(hj:j<3)(hh:0<h)(hh':h<6):
 srcRaw 162 r (pcol162 j) h=0 := by
 have H:=(List.all_eq_true.mp actual_scalar162) r (List.mem_range.mpr hr)
 have J:=(List.all_eq_true.mp H) j (List.mem_range.mpr hj)
 have I:=(List.all_eq_true.mp J) (h-1) (List.mem_range.mpr (by omega))
 have E : D5FullFixedLabel162.f r (pcol162 j) h=0 := by
   have L:h-1+1=h := by omega
   rw [L] at I
   simpa only [beq_iff_eq] using I
 rw [srcRaw_eq162 r (pcol162 j) h hr (pcol_bound162 j hj) hh',E]
 simp [Rat.div_def]
theorem det_positive162:det162>0 := by
 have H:=actual_positive162
 simp only [checkPositive162,Bool.and_eq_true,decide_eq_true_eq] at H
 exact H.1
theorem den_positive162(r:Nat)(hr:r<3):D5FullFixedLabel162.den r>0 := by
 have H:=actual_positive162
 simp only [checkPositive162,Bool.and_eq_true,decide_eq_true_eq] at H
 simpa using (List.all_eq_true.mp H.2) r (List.mem_range.mpr hr)
def sourceInv162(j c:Nat):Rat :=
 (invA162 j c:Rat)*(D5FullFixedLabel162.den c:Rat)/(det162:Rat)
def sourcePivot162(r j:Nat):Rat := srcRaw 162 r (pcol162 j) 0
def inverseProduct162(r c:Nat):Rat :=
 (List.range 3).foldl (fun z j=>z+sourcePivot162 r j*sourceInv162 j c) 0
theorem intProduct_eq162(r c:Nat)(hr:r<3)(hc:c<3):
 intProduct162 r c=(if r=c then ((D5FullFixedLabel162.den r*det162:Nat):Int) else 0) := by
 have H:=(List.all_eq_true.mp actual_inverse162) r (List.mem_range.mpr hr)
 simpa only [beq_iff_eq] using (List.all_eq_true.mp H) c (List.mem_range.mpr hc)
theorem source_right_inverse162(r c:Nat)(hr:r<3)(hc:c<3):
 inverseProduct162 r c=(if r=c then 1 else 0) := by
 unfold inverseProduct162
 rw [foldl_rat_num (List.range 3) (fun j=>rawA162 r j*(D5FullFixedLabel162.den c:Int)*invA162 j c)
    (fun j=>sourcePivot162 r j*sourceInv162 j c) ((D5FullFixedLabel162.den r*det162:Nat):Rat)]
 · change (intProduct162 r c:Rat)/((D5FullFixedLabel162.den r*det162:Nat):Rat)=_
   rw [intProduct_eq162 r c hr hc]
   by_cases E:r=c
   · subst c
     have H : (D5FullFixedLabel162.den r*det162:Nat)>0 := Nat.mul_pos (den_positive162 r hr) det_positive162
     have Hnz : ((D5FullFixedLabel162.den r*det162:Nat):Rat)≠0 := by
       intro hz
       exact (Nat.ne_of_gt H) (Rat.natCast_eq_zero_iff.mp hz)
     have Hself : ((D5FullFixedLabel162.den r*det162:Nat):Rat)/((D5FullFixedLabel162.den r*det162:Nat):Rat)=1 := by
       rw [Rat.div_def,Rat.mul_comm,Rat.inv_mul_cancel _ Hnz]
     simpa [Rat.intCast_natCast] using Hself
   · simp [E,Rat.div_def]
 · intro j hj
   unfold sourcePivot162 sourceInv162 rawA162
   rw [srcRaw_eq162 r (pcol162 j) 0 hr (pcol_bound162 j (List.mem_range.mp hj)) (by decide)]
   have H := term_eq (D5FullFixedLabel162.f r (pcol162 j) 0) (invA162 j c) 1 (D5FullFixedLabel162.den c) (D5FullFixedLabel162.den r) det162
   simpa only [Rat.intCast_ofNat,Rat.mul_one,Int.mul_one] using H
#print axioms actual_bounds162
#print axioms actual_scalar162
#print axioms actual_positive162
#print axioms actual_inverse162
#print axioms pcol_bound162
#print axioms pivot_lane_zero162
#print axioms det_positive162
#print axioms den_positive162
#print axioms intProduct_eq162
#print axioms source_right_inverse162
end D5PinnedSelectedPivotCore
