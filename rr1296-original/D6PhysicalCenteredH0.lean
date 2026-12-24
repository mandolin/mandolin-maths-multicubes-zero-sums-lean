import D6PhysicalTag1SessionFour
import D6LiteralH0Tapes
set_option linter.all false

set_option linter.all false
namespace D6Tag1KxLiteralTrace
structure Cub where
  c0 : Int
  c1 : Int
  c2 : Int
deriving DecidableEq, Repr
def Cub.add (a b : Cub) : Cub := ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2⟩
def Cub.mulLow (a b : Cub) : Cub :=
  ⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,a.c0*b.c2+a.c1*b.c1+a.c2*b.c0⟩
def Cub.noWrap (a b : Cub) : Bool :=
  decide (a.c1*b.c2+a.c2*b.c1=0 ∧ a.c2*b.c2=0)
def Cub.denLow (a : Cub) : Nat := if a.c2≠0 then 2 else if a.c1≠0 then 1 else 0
structure Kx where
  c : Cub
  err : Nat
deriving DecidableEq, Repr
def Kx.den (a : Kx) : Nat := max a.c.denLow a.err
def Kx.add (a b : Kx) : Kx := ⟨a.c.add b.c,max a.err b.err⟩
def Kx.mul (a b : Kx) : Kx := ⟨a.c.mulLow b.c,max (a.err+b.den) (a.c.denLow+b.err)⟩
def zero : Kx := ⟨⟨0,0,0⟩,0⟩
def scalar (a : Int) : Kx := ⟨⟨a,0,0⟩,0⟩
def literalMul (as bs : List Kx) : List Kx :=
  let as' := as.zipIdx
  let bs' := bs.zipIdx
  (List.range (as.length+bs.length-1)).map fun k=>
    as'.foldl (fun acc (a,i)=>
      bs'.foldl (fun t (b,j)=>if i+j=k then t.add (a.mul b) else t) acc) zero
def g8 : List Kx :=
  [⟨⟨0,0,8⟩,0⟩,⟨⟨-8,-8,-4⟩,0⟩,⟨⟨8,4,2⟩,0⟩,⟨⟨0,-2,-2⟩,0⟩,scalar 1]
def g9 : List Kx := [scalar (-2),scalar 1]
def state0 := literalMul [scalar 1] g8
def state1 := literalMul state0 g9
def state2 := literalMul state1 g9
def noWrap (a b : List Kx) := a.all (fun x=>b.all (fun y=>x.c.noWrap y.c))
theorem actual_noWrap_each : noWrap [scalar 1] g8=true ∧ noWrap state0 g9=true ∧ noWrap state1 g9=true := by decide
theorem physical_zero_lane_roll :
    state0.map Kx.err=[2,2,2,2,0] ∧
    state1.map Kx.err=[2,2,2,2,2,0] ∧
    state2.map Kx.err=[2,2,2,2,2,2,0] := by decide
theorem physical_H0_final :
    state2=[⟨⟨0,0,32⟩,2⟩,⟨⟨-32,-32,-48⟩,2⟩,⟨⟨64,48,32⟩,2⟩,
      ⟨⟨-40,-32,-20⟩,2⟩,⟨⟨12,12,10⟩,2⟩,⟨⟨-4,-2,-2⟩,2⟩,scalar 1] ∧
    state2.map Kx.den=[2,2,2,2,2,2,0] := by decide
#print axioms actual_noWrap_each
#print axioms physical_zero_lane_roll
#print axioms physical_H0_final
end D6Tag1KxLiteralTrace


namespace D6PhysicalH0Exact
open D6FormalActualPorts D6Tag1KxLiteralTrace
variable {A I K : Type*} [CommRing A] [Field K] [Fintype I]
def exponent (u : Port I A) (n : Nat) : I→Nat := fun k=>u.den k*n
def lowNumerator (d : I→A) (u : Port I A) (a : Cub) : A :=
  let b:=exponent u a.denLow
  let t:=fun i : Fin 3=>flat d (pPow u i.val) b
  (if a.c0=0 then 0 else (a.c0:A)*t 0)+
    (if a.c1=0 then 0 else (a.c1:A)*t 1)+
    (if a.c2=0 then 0 else (a.c2:A)*t 2)
def lowPort (d : I→A) (u : Port I A) (a : Cub) : Port I A :=
  ⟨lowNumerator d u a,exponent u a.denLow⟩
def errZero (u : Port I A) (j : Nat) : Port I A := ⟨0,exponent u j⟩
def physicalVal (d : I→A) (u : Port I A) (q : A) (a : Kx) : Port I A :=
  pAdd d (lowPort d u a.c) (pMul (pConst q) (errZero u a.err))
theorem actual_val_den (d : I→A) (u : Port I A) (q : A) (a : Kx) (i : I) :
    (physicalVal d u q a).den i=u.den i*a.den := by
  simp only [physicalVal,pAdd,pMul,pConst,lowPort,errZero,exponent,zero_add,Kx.den]
  rw [Nat.mul_max_mul_left]
def actualH0 (d : I→A) (u : Port I A) (q : A) (i : Fin 7) : Port I A :=
  physicalVal d u q ((state2[i.val]?).getD D6Tag1KxLiteralTrace.zero)
theorem actual_H0_den_all (d : I→A) (u : Port I A) (q : A) (i : Fin 7) (k : I) :
    (actualH0 d u q i).den k=if i.val<6 then 2*u.den k else 0 := by
  unfold actualH0
  rw [actual_val_den,physical_H0_final.1]
  fin_cases i <;> norm_num [Kx.den,Cub.denLow,scalar,mul_comm]
theorem actual_H0_final_num (d : I→A) (u : Port I A) (q : A) :
    (actualH0 d u q 6).num=1 := by
  unfold actualH0
  rw [physical_H0_final.1]
  simp [physicalVal,scalar,Cub.denLow,lowPort,lowNumerator,exponent,errZero,
    pAdd,pMul,pConst,flat,pPow,m]
#print axioms actual_H0_den_all
#print axioms actual_H0_final_num
end D6PhysicalH0Exact

namespace D6PhysicalH0Exact
open D6FormalActualPorts D6Tag1KxLiteralTrace
variable {A I : Type*} [CommRing A] [Fintype I]
theorem flat_pow_two_0 (d : I→A) (u : Port I A) :
    flat d (pPow u 0) (exponent u 2)=(m d u.den)^2 := by
  simp [flat,pPow,exponent,mon_mul]
theorem flat_pow_two_1 (d : I→A) (u : Port I A) :
    flat d (pPow u 1) (exponent u 2)=u.num*m d u.den := by
  have h : (fun i=>u.den i*2-u.den i)=u.den := by funext i; omega
  simp [flat,pPow,exponent,h]
theorem flat_pow_two_2 (d : I→A) (u : Port I A) :
    flat d (pPow u 2) (exponent u 2)=u.num^2 := by
  simp [flat,pPow,exponent,m]
theorem physicalVal_quad_num (d : I→A) (u : Port I A) (q : A) (a : Cub) (ha : a.c2≠0) :
    (physicalVal d u q ⟨a,2⟩).num=
      (a.c0:A)*(m d u.den)^2+(a.c1:A)*u.num*m d u.den+(a.c2:A)*u.num^2 := by
  have H : a.denLow=2 := if_pos ha
  simp only [physicalVal,pAdd,lowPort,errZero,pMul,pConst,zero_add,mul_zero,H,max_self,flat]
  have h : (fun i=>exponent u 2 i-exponent u 2 i)=fun _=>0 := by funext i; simp
  rw [h]
  simp only [m,pow_zero,Finset.prod_const_one,mul_one,zero_mul,add_zero]
  unfold lowNumerator
  rw [H]
  simp only [flat_pow_two_0,flat_pow_two_1,flat_pow_two_2,if_neg ha,mul_assoc]
  by_cases h0:a.c0=0 <;> by_cases h1:a.c1=0 <;> simp [h0,h1,flat_pow_two_0,flat_pow_two_1,flat_pow_two_2,m,mul_assoc]
theorem actual_H0_first_six_nums (d : I→A) (u : Port I A) (q : A) (i : Fin 6) :
    let a := ((state2[i.val]?).getD D6Tag1KxLiteralTrace.zero).c
    (actualH0 d u q ⟨i.val,by omega⟩).num=
      (a.c0:A)*(m d u.den)^2+(a.c1:A)*u.num*m d u.den+(a.c2:A)*u.num^2 := by
  unfold actualH0
  rw [physical_H0_final.1]
  fin_cases i <;> apply physicalVal_quad_num <;> decide
#print axioms physicalVal_quad_num
#print axioms actual_H0_first_six_nums
end D6PhysicalH0Exact

namespace D6PhysicalH0Exact
open Polynomial D6FormalActualPorts D6Tag1KxLiteralTrace D6LiteralTapes
  GammaActualIntegralFixedHandoff GammaActualAllFixedNat GammaActualG7G8
variable {A I K : Type*} [CommRing A] [Field K] [CharZero K] [Fintype I]
theorem H0_val_first6 (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (u : Port I A) (q : A) (i : Fin 6) :
    let a:=((state2[i.val]?).getD D6Tag1KxLiteralTrace.zero).c
    value φ d (actualH0 d u q ⟨i.val,by omega⟩)=
      (a.c0:K)+(a.c1:K)*value φ d u+(a.c2:K)*(value φ d u)^2 := by
  dsimp only
  unfold value
  rw [actual_H0_first_six_nums]
  have hD : (actualH0 d u q ⟨i.val,by omega⟩).den=(fun k=>u.den k*2) := by
    funext k
    rw [actual_H0_den_all,if_pos i.isLt,mul_comm]
  rw [hD,mon_mul,map_pow]
  simp only [map_add,map_mul,map_pow,map_intCast]
  field_simp [den_unit φ d hd u.den]
  <;> ring
theorem H0_val_last (φ : A→+*K) (d : I→A) (u : Port I A) (q : A) :
    value φ d (actualH0 d u q 6)=1 := by
  have H : (actualH0 d u q 6).den=fun _=>0 := by
    funext k
    rw [actual_H0_den_all]
    rfl
  simp [value,actual_H0_final_num,H,m]
def fixedCenterU (d raw : Fin 364→A) (q : A) (uBefore : Port (Fin 364) A) :=
  (physCenter d 139 uBefore q (raw 139) (raw 140) (raw 141)).1
def fixedCenterI (d raw : Fin 364→A) (q : A) (iBefore : Port (Fin 364) A) :=
  (physCenter d 139 iBefore q (raw 139) (raw 140) (raw 142)).1
def centeredH0 (d raw : Fin 364→A) (q : A) (uBefore : Port (Fin 364) A) (i : Fin 7) :=
  actualH0 d (fixedCenterU d raw q uBefore) q i
theorem exact_tag1_H0_poly (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (u : Port I A) (q : A) (i0 : K) :
    polyOf (value φ d ∘ actualH0 d u q)=
      prodH (⟨false,false,false,false,0,0,0,1⟩ : Tag) (value φ d u) i0 := by
  have hv : ∀i:Fin 6,
      let a:=((state2[i.val]?).getD D6Tag1KxLiteralTrace.zero).c
      value φ d (actualH0 d u q (Fin.castLE (by decide) i))=
        (a.c0:K)+(a.c1:K)*value φ d u+(a.c2:K)*(value φ d u)^2 :=
    H0_val_first6 φ d hd u q
  have hlast : Fin.last 6=(6:Fin 7) := by decide
  have hc (j : Fin 6) : j.castSucc=Fin.castLE (show 6≤7 by decide) j := Fin.ext rfl
  unfold polyOf
  rw [show (∑ i:Fin 7,C ((value φ d ∘ actualH0 d u q) i)*X^i.val)=
    (∑ i:Fin 6,C ((value φ d ∘ actualH0 d u q) (Fin.castLE (by decide) i))*X^i.val)+
      C (value φ d (actualH0 d u q 6))*X^6 by
        simpa only [hc,hlast,Fin.val_castLE,Fin.val_castSucc,Fin.val_last,show (6:Fin 7).val=6 by decide,Function.comp_apply] using
          (Fin.sum_univ_castSucc (fun i:Fin 7=>C ((value φ d ∘ actualH0 d u q) i)*X^i.val))]
  simp only [Function.comp_apply,hv,H0_val_last,physical_H0_final.1]
  unfold prodH D
  norm_num [flag,Tag.l,Tag.d,GammaActualFixedStartJoined.labell,GammaActualFixedStartJoined.labelh,
    GammaActualFixedStartJoined.labelD,GammaFixedSupportCoprime.g9,Fin.sum_univ_succ,Fin.sum_univ_zero,
    map_add,map_mul,map_pow,map_one,map_ofNat,reflectX_C,reflectX_X]
  ring
theorem physical_fixed_center_lane (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (uBefore : Port (Fin 364) A) (h139 : d 139=raw 139+raw 140*q) :
    value φ d (fixedCenterU d raw q uBefore)=value φ d uBefore+
      φ q*value φ d (physCenter d 139 uBefore q (raw 139) (raw 140) (raw 141)).2 :=
  physical_session_center φ d hd 139 _ q _ _ _ h139
#print axioms exact_tag1_H0_poly
#print axioms physical_fixed_center_lane
end D6PhysicalH0Exact


namespace D6PhysicalH0Exact
open Polynomial D6FormalActualPorts D6LiteralTapes
  GammaActualIntegralFixedHandoff GammaActualAllFixedNat
variable {A K : Type*} [CommRing A] [Field K] [CharZero K]
def fixedLead137 (d raw : Fin 364→A) (q b : A) :=
  physInv d 137 (pConst b) (raw 137) (raw 138)
def actual_u_from_lower (d raw : Fin 364→A) (q b bU : A) :=
  fixedCenterU d raw q (pMul (fixedLead137 d raw q b).1 (pConst bU))
def actual_i_from_lower (d raw : Fin 364→A) (q b bI : A) :=
  fixedCenterI d raw q (pMul (fixedLead137 d raw q b).1 (pConst bI))
theorem centered_H0_from_lower (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q b bU bI : A) :
    let u:=actual_u_from_lower d raw q b bU
    let i:=actual_i_from_lower d raw q b bI
    polyOf (value φ d ∘ actualH0 d u q)=
      prodH (⟨false,false,false,false,0,0,0,1⟩ : Tag) (value φ d u) (value φ d i) := by
  exact exact_tag1_H0_poly φ d hd _ q _
#print axioms centered_H0_from_lower
end D6PhysicalH0Exact
