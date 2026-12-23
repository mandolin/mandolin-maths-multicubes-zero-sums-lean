import D6PhysicalQuotient
set_option linter.all false
namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalQuotient D6PhysicalComp36 D6PhysicalProjectionCenters D6ActualMovingTwo
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
abbrev atPad {n : Nat} (a : Fin n→PT) (k : Nat) : PT := padded (List.ofFn a) k
def mt (d : Fin 364→A) {n m : Nat} (a : Fin n→PT) (b : Fin m→PT) (k : Fin (n+m-1)) := mulTape d a b k.val
def addT (d : Fin 364→A) {n m : Nat} (a : Fin n→PT) (b : Fin m→PT) (k : Fin (max n m)) :=
  pAdd d (atPad a k.val) (atPad b k.val)
def negT {n : Nat} (a : Fin n→PT) (k : Fin n) := pNeg (a k)
def sc {n : Nat} (v : PT) (a : Fin n→PT) (k : Fin n) := pMul v (a k)
noncomputable def pol (φ : A→+*K) (d : Fin 364→A) {n : Nat} (a : Fin n→PT) := polyOf (value φ d ∘ a)
theorem pol_mul (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0) {n m : Nat}
    (a : Fin n→PT) (b : Fin m→PT) :
    pol φ d (mt d a b)=pol φ d a*pol φ d b :=
  full_mul_tape φ d hd a b
theorem pol_add (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0) {n m : Nat}
    (a : Fin n→PT) (b : Fin m→PT) :
    pol φ d (addT d a b)=pol φ d a+pol φ d b := by
  ext k
  rw [pol,polyOf_coeff,coeff_add]
  by_cases hk:k<max n m
  · rw [dif_pos hk]
    change value φ d (pAdd d (atPad a k) (atPad b k))=_
    rw [value_add φ d _ _ hd,D6PhysicalMovingInputs.value_padded_polyOf,D6PhysicalMovingInputs.value_padded_polyOf]
    rfl
  · rw [dif_neg hk,pol,pol,polyOf_coeff,polyOf_coeff,dif_neg (by omega),dif_neg (by omega),add_zero]
theorem pol_neg (φ : A→+*K) (d : Fin 364→A) {n : Nat} (a : Fin n→PT) :
    pol φ d (negT a)=-(pol φ d a) := by
  ext k
  by_cases hk:k<n <;> simp [pol,polyOf_coeff,coeff_neg,hk,negT,value_neg]
theorem pol_sc (φ : A→+*K) (d : Fin 364→A) {n : Nat} (v : PT) (a : Fin n→PT) :
    pol φ d (sc v a)=C (value φ d v)*pol φ d a := by
  ext k
  by_cases hk:k<n <;> simp [pol,polyOf_coeff,hk,coeff_C_mul,sc,value_mul]
def cube9 (d : Fin 364→A) (z : Fin 9→PT) : Fin 25→PT := mt d z (mt d z z)
def num9 (d : Fin 364→A) (z : Fin 9→PT) (P : Fin 7→PT) : Fin 25→PT :=
  addT d (cube9 d z) (negT P)

def sourceScalarCubeErr (d : Fin 364→A) (x y q : PT) : PT :=
  pMul y (pAdd d (pAdd d (pMul (pMul (pConst 3) x) x)
    (pMul (pMul (pMul (pConst 3) q) x) y)) (pMul (pMul (pMul q q) y) y))
theorem sourceScalarCubeErr_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (x y q : PT) :
    value φ d (sourceScalarCubeErr d x y q)=D6ActualMoving.cbErr (value φ d x) (value φ d y) (value φ d q) := by
  simp only [sourceScalarCubeErr,D6ActualMoving.cbErr,value_add φ d _ _ hd,value_mul,value_const,map_ofNat]
  ring

def cubeErr9 (d : Fin 364→A) (q : A) (z v : Fin 9→PT) : Fin 25→PT :=
  mt d v (addT d (addT d (sc (pConst 3) (mt d z z))
    (sc (pMul (pConst 3) (pConst q)) (mt d z v)))
      (sc (pMul (pConst q) (pConst q)) (mt d v v)))
def EfinalTape (d : Fin 364→A) (q : A) (Df DD : Nat→PT)
    (Zf Ef dx dy : Fin 9→PT) (Pe : Fin 7→PT) : Fin 9→PT :=
  let rx := quotTape d (n:=9) Df (num9 d Zf Pe)
  let e := addT d (addT d Ef (cubeErr9 d q Zf dy)) (negT (mt d dx rx))
  initialRemainder d 9 DD (List.ofFn e)
theorem physical_num9 (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (z : Fin 9→PT) (P : Fin 7→PT) :
    pol φ d (num9 d z P)=(pol φ d z)^3-pol φ d P := by
  unfold num9
  calc
    _ = pol φ d (cube9 d z) + pol φ d (negT P) := pol_add φ d hd (cube9 d z) (negT P)
    _ = _ := by
      unfold cube9
      simp only [pol_mul φ d hd, pol_neg]
      ring
theorem physical_cubeErr (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (z v : Fin 9→PT) :
    pol φ d (cubeErr9 d q z v)=
      GammaActualLowerTerminal.cubeErr (pol φ d z) (pol φ d v) (C (φ q)) := by
  let a := sc (pConst 3) (mt d z z)
  let b := sc (pMul (pConst 3) (pConst q)) (mt d z v)
  let c := sc (pMul (pConst q) (pConst q)) (mt d v v)
  change pol φ d (mt d v (addT d (addT d a b) c)) = _
  rw [pol_mul φ d hd v (addT d (addT d a b) c),
    pol_add φ d hd (addT d a b) c, pol_add φ d hd a b]
  dsimp only [a,b,c]
  rw [pol_sc φ d (pConst 3) (mt d z z),
    pol_sc φ d (pMul (pConst 3) (pConst q)) (mt d z v),
    pol_sc φ d (pMul (pConst q) (pConst q)) (mt d v v),
    pol_mul φ d hd z z, pol_mul φ d hd z v, pol_mul φ d hd v v]
  simp only [value_mul,value_const,value_pow,map_ofNat,C_mul,C_ofNat,map_pow,
    GammaActualLowerTerminal.cubeErr]
  ring
theorem actual_Efinal_quotient_tape (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (Df DD : Nat→PT) (Df' DD' : K[X])
    (hm : Df'.Monic) (hn : Df'.natDegree=9) (hb : ∀ k,value φ d (Df k)=Df'.coeff k)
    (hm' : DD'.Monic) (hn' : DD'.natDegree=9) (hb' : ∀ k,value φ d (DD k)=DD'.coeff k)
    (Zf Ef dx dy : Fin 9→PT) (Pe : Fin 7→PT) :
    pol φ d (EfinalTape d q Df DD Zf Ef dx dy Pe)=
       (pol φ d Ef+GammaActualLowerTerminal.cubeErr (pol φ d Zf) (pol φ d dy) (C (φ q))-
         pol φ d dx*(((pol φ d Zf)^3-pol φ d Pe)/ₘ Df'))%ₘ DD' := by
  unfold EfinalTape
  change polyOf (value φ d ∘ initialRemainder d 9 DD (List.ofFn _))=_
  rw [dv_tape φ d hd _ DD DD' hm' hn' hb']
  change pol φ d (addT d (addT d Ef (cubeErr9 d q Zf dy))
       (negT (mt d dx (quotTape d (n:=9) Df (num9 d Zf Pe)))))%ₘDD'=_
  rw [pol_add φ d hd,pol_add φ d hd,physical_cubeErr φ d hd,pol_neg,pol_mul φ d hd]
  have H := quotTape_exact φ d hd Df (num9 d Zf Pe) Df' hm hn hb
  change pol φ d (quotTape d (n:=9) Df (num9 d Zf Pe))=pol φ d (num9 d Zf Pe)/ₘDf' at H
  simp only [H,physical_num9 φ d hd,sub_eq_add_neg]
#print axioms actual_Efinal_quotient_tape
end D6PhysicalActualELiteral

namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalQuotient D6PhysicalComp36 D6PhysicalProjectionCenters D6ActualMovingTwo D6Tag1ActualProjective
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def rawDXL (d : Fin 364→A) (eps : PT) (D0 : Fin 10→PT) (k : Fin 9) : PT :=
  cpTape d eps 9 D0 ⟨k.val,by omega⟩
def EfTape (d : Fin 364→A) (q : A) (D0 Df : Nat→PT) (d0 : Fin 10→PT)
    (Z E : Fin 9→PT) (eps h j18 j5 : PT) (Pe : Fin 7→PT) :
    Fin 9→PT :=
  let r := quotTape d (n:=9) D0 (num9 d Z poleP)
  let RX := cpTape d eps 15 r
  let EX := cpTape d eps 8 E
  let s := pMul (pConst 81) (pPow h 5)
  let e := addT d
    (sc (pPow s 3) (addT d EX (negT (sc j18 (mt d (rawDXL d eps d0) RX)))))
    (sc (sourceScalarCubeErr d (pConst 1) j5 (pConst q)) Pe)
  initialRemainder d 9 Df (List.ofFn e)
theorem pole_P_physical (φ : A→+*K) (d : Fin 364→A) :
    pol φ d (poleP : Fin 7→PT)=GammaActualLowerTerminal.P := by
  simp [pol,polyOf,poleP,Fin.sum_univ_succ,value_const,map_ofNat,map_neg,C_neg,C_ofNat,
    GammaActualLowerTerminal.P] <;> ring
set_option maxHeartbeats 560000 in
theorem actual_Ef_quotient_tape (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D0 Df : Nat→PT) (D0' Df' : K[X])
    (hm : D0'.Monic) (hn : D0'.natDegree=9) (hb : ∀ k,value φ d (D0 k)=D0'.coeff k)
    (hm' : Df'.Monic) (hn' : Df'.natDegree=9) (hb' : ∀ k,value φ d (Df k)=Df'.coeff k)
    (d0 : Fin 10→PT) (Z E : Fin 9→PT) (eps h j18 j5 : PT) (Pe : Fin 7→PT) :
    let g := GammaActualLowerTerminal.change36 (value φ d eps)
    let s := 81*(C (value φ d h))^5
    pol φ d (EfTape d q D0 Df d0 Z E eps h j18 j5 Pe)=
      (s^3*(g (pol φ d E)-C (value φ d j18)*pol φ d (rawDXL d eps d0)*
          g (((pol φ d Z)^3-GammaActualLowerTerminal.P)/ₘ D0'))+
        pol φ d Pe*GammaActualLowerTerminal.cubeErr 1 (C (value φ d j5)) (C (φ q)))%ₘ Df' := by
  dsimp only [EfTape,pol]
  rw [dv_tape φ d hd _ Df Df' hm' hn' hb']
  let r := quotTape d (n:=9) D0 (num9 d Z poleP)
  let RX := cpTape d eps 15 r
  let EX := cpTape d eps 8 E
  let sp := pMul (pConst 81) (pPow h 5)
  change pol φ d (addT d (sc (pPow sp 3)
      (addT d EX (negT (sc j18 (mt d (rawDXL d eps d0) RX)))))
      (sc (sourceScalarCubeErr d (pConst 1) j5 (pConst q)) Pe))%ₘDf'=_
  simp only [pol_add φ d hd,pol_mul φ d hd,pol_sc,pol_neg]
  have hx : pol φ d RX=GammaActualLowerTerminal.change36 (value φ d eps) (pol φ d r) :=
    cpTape_exact φ d hd eps 15 r
  have he : pol φ d EX=GammaActualLowerTerminal.change36 (value φ d eps) (pol φ d E) :=
    cpTape_exact φ d hd eps 8 E
  have hr : pol φ d r=pol φ d (num9 d Z poleP)/ₘD0' :=
    quotTape_exact φ d hd D0 (num9 d Z poleP) D0' hm hn hb
  rw [hx,he,hr,physical_num9 φ d hd,pole_P_physical]
  simp only [sp,value_mul,value_const,value_pow,map_ofNat,map_mul,map_pow,C_ofNat,
    map_one,sourceScalarCubeErr_value φ d hd,D6ActualMoving.cbErr,GammaActualLowerTerminal.cubeErr]
  apply congrArg (fun x : K[X] => x %ₘ Df')
  unfold pol
  simp only [map_add,map_mul,map_pow,C_ofNat,map_one,sub_eq_add_neg]
  ring
#print axioms actual_Ef_quotient_tape
end D6PhysicalActualELiteral



namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalQuotient D6PhysicalComp36 D6PhysicalProjectionCenters D6ActualMovingTwo
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def cubeT (d : Fin 364→A) {l : Nat} (a : Fin l→PT) := mt d a (mt d a a)
def EZTape (d : Fin 364→A) (q : A) (D0 : Nat→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    (E0 Z0 de inv : Fin 9→PT) (ei : PT) : Fin 9→PT :=
  let β := addT d (mt d poleP (cubeT d c)) (negT (cubeT d b))
  let u := mt d (mt d (cubeT d inv) β) E0
  let v := sc (sourceScalarCubeErr d (pConst 1) ei (pConst q)) poleP
  let e := addT d (addT d u v) (cubeErr9 d q Z0 de)
  initialRemainder d 9 D0 (List.ofFn e)
set_option maxHeartbeats 550000 in
theorem actual_EZ_tape (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D0 : Nat→PT) (D0' : K[X])
    (hm : D0'.Monic) (hn : D0'.natDegree=9) (hb : ∀ k,value φ d (D0 k)=D0'.coeff k)
    (b : Fin 10→PT) (c : Fin 8→PT) (E0 Z0 de inv : Fin 9→PT) (ei : PT) :
    pol φ d (EZTape d q D0 b c E0 Z0 de inv ei)=
      ((pol φ d inv)^3*(GammaActualLowerTerminal.P*(pol φ d c)^3-(pol φ d b)^3)*pol φ d E0+
      GammaActualLowerTerminal.P*GammaActualLowerTerminal.cubeErr 1 (C (value φ d ei)) (C (φ q))+
      GammaActualLowerTerminal.cubeErr (pol φ d Z0) (pol φ d de) (C (φ q)))%ₘ D0' := by
  dsimp only [EZTape,pol]
  rw [dv_tape φ d hd _ D0 D0' hm hn hb]
  change pol φ d (addT d (addT d (mt d (mt d (cubeT d inv)
      (addT d (mt d poleP (cubeT d c)) (negT (cubeT d b)))) E0)
      (sc (sourceScalarCubeErr d (pConst 1) ei (pConst q)) poleP))
        (cubeErr9 d q Z0 de))%ₘD0'=_
  simp only [pol_add φ d hd,pol_mul φ d hd,pol_neg,pol_sc,cubeT,pole_P_physical,
    physical_cubeErr φ d hd,sourceScalarCubeErr_value φ d hd,value_const,map_one,
    D6ActualMoving.cbErr,GammaActualLowerTerminal.cubeErr,map_add,map_mul,map_pow,C_ofNat]
  apply congrArg (fun x : K[X] => x %ₘ D0')
  unfold pol
  ring
#print axioms actual_EZ_tape
end D6PhysicalActualELiteral


namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalQuotient D6PhysicalComp36 D6PhysicalProjectionCenters D6ActualMovingTwo
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def E0Tape (d : Fin 364→A) (D0 : Nat→PT) {l m : Nat}
    (H : Fin l→PT) (G zeta : Fin 10→PT) (err : Fin m→PT) (t ell : PT) : Fin 9→PT :=
  let src := addT d err (negT (mt d H (addT d (sc t G) (sc ell zeta))))
  initialRemainder d 9 D0 (List.ofFn src)
theorem actual_E0_tape (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D0 : Nat→PT) (D0' : K[X]) (hm : D0'.Monic) (hn : D0'.natDegree=9)
    (hb : ∀ k,value φ d (D0 k)=D0'.coeff k) {l m : Nat}
    (H : Fin l→PT) (G zeta : Fin 10→PT) (err : Fin m→PT) (t ell : PT) :
    pol φ d (E0Tape d D0 H G zeta err t ell)=
       (pol φ d err - pol φ d H*(C (value φ d t)*pol φ d G+
          C (value φ d ell)*pol φ d zeta))%ₘD0' := by
  dsimp only [E0Tape,pol]
  rw [dv_tape φ d hd _ D0 D0' hm hn hb]
  change pol φ d (addT d err (negT (mt d H (addT d (sc t G) (sc ell zeta)))))%ₘD0'=_
  simp only [pol_add φ d hd,pol_mul φ d hd,pol_neg,pol_sc,sub_eq_add_neg]
  rfl
#print axioms actual_E0_tape
end D6PhysicalActualELiteral



namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalQuotient D6PhysicalComp36 D6PhysicalProjectionCenters D6ActualMovingTwo
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def EcompleteTape (d raw : Fin 364→A) (q : A)
    (D0 Df DD : Nat→PT) (d0 : Fin 10→PT)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    {l m : Nat} (H : Fin l→PT) (G zeta : Fin 10→PT) (err : Fin m→PT)
    (t ell eps h j18 j5 : PT) (Pe : Fin 7→PT) : Fin 9→PT :=
  let R := List.ofFn (projectionR d a b c)
  let inv := D6PhysicalProjectionZ.projectInvTape d raw D0 R
  let ei := (physInv d 228 (D6LiteralAdjMV.actualSupportD d 8 D0 R).1 (raw 228) (raw 229)).2
  let z0 := D6PhysicalProjectionZ.Z0Tape d raw D0 R a b c
  let e0 := E0Tape d D0 H G zeta err t ell
  let Z := fun k=>(centerZ d raw q k (z0 k)).1
  let de := fun k=>(centerZ d raw q k (z0 k)).2
  let eZ := EZTape d q D0 b c e0 z0 de inv ei
  let ef := EfTape d q D0 Df d0 Z eZ eps h j18 j5 Pe
  let Zf := rescaleZ d eps h Z
  let dx := fun k=>(centerD d raw q k (rescaleD d eps h d0 k)).2
  let dy := fun k=>(centerY d raw q k (Zf k)).2
  EfinalTape d q Df DD Zf ef dx dy Pe
end D6PhysicalActualELiteral



namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def jTape (d : Fin 364→A) (q : A) (tau : PT) (n : Nat) : PT :=
  let b := pAdd d (pConst 1) (pMul (pConst q) tau)
  pMul tau (((List.range n).map fun k=>pPow b k).foldl (pAdd d) (pConst 0))
theorem geom_list (x : K[X]) (n : Nat) :
    ((List.range n).map (fun k=>x^k)).sum=GammaActualLowerTerminal.geom x n := by
  have gx (n : Nat) : GammaActualLowerTerminal.geom x (n+1)=
      GammaActualLowerTerminal.geom x n+x^n := by
    induction n with
    | zero => simp [GammaActualLowerTerminal.geom]
    | succ n ih =>
      rw [GammaActualLowerTerminal.geom, ih,pow_succ]
      have h : GammaActualLowerTerminal.geom x (n+1)=1+x*GammaActualLowerTerminal.geom x n := rfl
      linear_combination h.symm.trans ih
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,ih,gx]
theorem jTape_exact (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (tau : PT) (n : Nat) :
    C (value φ d (jTape d q tau n))=
      C (value φ d tau)*GammaActualLowerTerminal.geom (1+C (φ q)*C (value φ d tau)) n := by
  rw [jTape,value_mul,fold_left_value φ d hd,value_const,map_zero,zero_add,map_mul]
  congr 1
  rw [←geom_list]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at *
    rw [map_add,ih]
    simp [value_pow,value_add φ d _ _ hd,value_const,value_mul,map_pow,map_mul,map_add,map_one]
#print axioms jTape_exact
end D6PhysicalActualELiteral

namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def intPhase (negate : Bool) : Int := if negate then -1 else 1
def peTape (negate : Bool) : Fin 7→PT :=
  let e:=intPhase negate
  ![pConst 0,pConst (e^5:A),pConst (45*(e^4:A)),pConst (1080*(e^3:A)),
    pConst (14580*(e^2:A)),pConst (104976*(e:A)),pConst 314928]
theorem peTape_value (φ : A→+*K) (d : Fin 364→A) (negate : Bool) :
    pol φ d (peTape negate)=GammaActualLowerTerminal.Pe (intPhase negate:K) := by
  cases negate <;>
   (simp [pol,polyOf,Fin.sum_univ_succ,peTape,intPhase,value_const,map_ofNat,map_mul,map_pow,map_neg,
    GammaActualLowerTerminal.Pe,C_ofNat] <;> ring)
#print axioms peTape_value
end D6PhysicalActualELiteral


namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def monic9Tape (a : Fin 9→PT) (k : Fin 10) : PT :=
  if h:k.val<9 then a ⟨k.val,h⟩ else pConst 1
theorem monic9Tape_value (φ : A→+*K) (d : Fin 364→A) (a : Fin 9→PT) :
    pol φ d (monic9Tape a)=pol φ d a+X^9 := by
  ext k
  rcases lt_trichotomy k 9 with h|rfl|h
  · simp [pol,polyOf_coeff,monic9Tape,h,show k<10 by omega,coeff_add,coeff_X_pow,ne_of_lt h,Ne.symm (ne_of_lt h)]
  · simp [pol,polyOf_coeff,monic9Tape,coeff_add,coeff_X_pow,value_const]
  · simp [pol,polyOf_coeff,show ¬k<10 by omega,coeff_add,coeff_X_pow,not_lt_of_ge h.le,ne_of_gt h,ne_of_lt h]
theorem monic9Tape_spec (φ : A→+*K) (d : Fin 364→A) (a : Fin 9→PT) :
    (pol φ d (monic9Tape a)).Monic ∧ (pol φ d (monic9Tape a)).natDegree=9 := by
  rw [monic9Tape_value,add_comm]
  apply D6PhysicalMovingInputs.monic_lead_shape
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  simp [pol,polyOf_coeff,show ¬k<9 by exact not_lt_of_ge hk]
#print axioms monic9Tape_spec
end D6PhysicalActualELiteral

