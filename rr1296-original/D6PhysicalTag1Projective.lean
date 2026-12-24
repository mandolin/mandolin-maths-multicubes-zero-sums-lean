import D6PhysicalTag1SessionFour
import D6ActualMovingProduction
set_option linter.all false
namespace D6Tag1ActualProjective
open Polynomial D6FormalActualPorts D6ActualMoving
variable {A K : Type*} [CommRing A] [Field K]
abbrev P := Port (Fin 364) A
def iRead (j : Fin 4) : Fin 364 := ⟨143+6*j.val,by omega⟩
def iNext (j : Fin 4) : Fin 364 := ⟨144+6*j.val,by omega⟩
def cRead (j : Fin 4) : Fin 364 := ⟨145+6*j.val,by omega⟩
def cNext (j : Fin 4) : Fin 364 := ⟨146+6*j.val,by omega⟩
def rxRead (j : Fin 4) : Fin 364 := ⟨147+6*j.val,by omega⟩
def ryRead (j : Fin 4) : Fin 364 := ⟨148+6*j.val,by omega⟩
def band (j : Fin 4) : Nat := if j.val<3 then 4 else 1
def phase (j : Fin 4) : Nat := if j.val<3 then 1 else 4
def zInput (j : Fin 4) (Z : P (A:=A)) : P (A:=A) := pMul (pConst (band j:A)) Z
def projInv (d raw : Fin 364→A) (j : Fin 4) (Z : P (A:=A)) :=
  physInv d (iRead j) (zInput j Z) (raw (iRead j)) (raw (iNext j))
def xyStart (d raw : Fin 364→A) (j : Fin 4) (Z T : P (A:=A)) :=
  pMul (projInv d raw j Z).1 T
def projectXY (d raw : Fin 364→A) (q : A) (j : Fin 4) (Z T : P (A:=A)) (isy : Bool) :=
  physCenter d (cRead j) (xyStart d raw j Z T) q
    (raw (cRead j)) (raw (cNext j)) (raw (if isy then ryRead j else rxRead j))
def pErr (d : Fin 364→A) (x w q : P (A:=A)) :=
  pAdd d
    (pAdd d (pMul (pMul (pConst 3) (pPow x 2)) w)
      (pMul (pMul (pMul (pConst 3) q) x) (pPow w 2)))
    (pMul (pPow q 2) (pPow w 3))
noncomputable def projective (d raw : Fin 364→A) (q : A) (j : Fin 4) (X Y Z E : P (A:=A)) :
    P (A:=A) × P (A:=A) × P (A:=A) :=
  let h := projInv d raw j Z
  let x0 := xyStart d raw j Z X
  let y0 := xyStart d raw j Z Y
  let z0 := pMul h.1 (zInput j Z)
  let x := projectXY d raw q j Z X false
  let y := projectXY d raw q j Z Y true
  let e0 := pMul (pMul (pConst (band j:A)) (pPow h.1 3)) E
  let e1 := pMul (pConst (band j:A)) (pErr d x0 x.2 (pConst q))
  let e2 := pMul (pConst (phase j:A)) (pErr d z0 (pNeg h.2) (pConst q))
  let e3 := pAdd d (pMul y.2 (pAdd d y0 y.1)) (pNeg (pMul h.2 (pPow y0 2)))
  ⟨x.1,y.1,pAdd d (pAdd d (pAdd d e0 e1) e2) (pNeg e3)⟩
theorem pErr_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀ k,φ (d k)≠0)
    (x w q : P (A:=A)) :
    value φ d (pErr d x w q)=cbErr (value φ d x) (value φ d w) (value φ d q) := by
  simp only [pErr,cbErr,value_add φ d _ _ hd,value_mul,value_pow,value_const,map_ofNat]
theorem actual_four_projective (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀k,φ (d k)≠0)
    (q : A) (j : Fin 4) (X Y Z E : P (A:=A))
    (hInv : d (iRead j)=raw (iRead j)*(zInput j Z).num+raw (iNext j)*q)
    (hCenter : d (cRead j)=raw (cRead j)+raw (cNext j)*q)
    (hP : value φ d X^3+(if j.val<3 then 16 else 4)*value φ d Z^3-
         value φ d Y^2*value φ d Z=φ q*value φ d E) :
    let p:=projective d raw q j X Y Z E
    (band j:K)*(value φ d p.1)^3+(phase j:K)-(value φ d p.2.1)^2=φ q*value φ d p.2.2 := by
  let h:=projInv d raw j Z
  let x:=projectXY d raw q j Z X false
  let y:=projectXY d raw q j Z Y true
  have hI := physical_session_inverse φ d hd _ _ q _ _ hInv
  have hX := physical_session_center φ d hd (cRead j) (xyStart d raw j Z X) q (raw (cRead j)) (raw (cNext j)) (raw (rxRead j)) hCenter
  have hY := physical_session_center φ d hd (cRead j) (xyStart d raw j Z Y) q (raw (cRead j)) (raw (cNext j)) (raw (ryRead j)) hCenter
  change value φ d h.1 *value φ d (zInput j Z)=_ at hI
  change value φ d x.1=value φ d (xyStart d raw j Z X)+φ q*value φ d x.2 at hX
  change value φ d y.1=value φ d (xyStart d raw j Z Y)+φ q*value φ d y.2 at hY
  simp only [xyStart,zInput,value_mul,value_const,map_natCast] at hI hX hY
  have hPk : (band j:K)*(value φ d X)^3+(phase j:K)*((band j:K)*value φ d Z)^3-
       (value φ d Y)^2*((band j:K)*value φ d Z)=φ q*((band j:K)*value φ d E) := by
    by_cases hj : j.val < 3 <;> simp only [band,phase,hj,if_true,if_false,Nat.cast_ofNat,Nat.cast_one] at * <;>
      first | linear_combination 4*hP | linear_combination hP
  have H := projective_run (band j:K) (phase j:K)
     (value φ d X) (value φ d Y) (value φ d Z) (value φ d E) (φ q)
     (value φ d h.1) (value φ d h.2) (value φ d x.2) (value φ d y.2) hPk hI
  dsimp only at H
  change (band j:K)*value φ d x.1^3+(phase j:K)-value φ d y.1^2=_
  unfold projective
  dsimp only
  rw [hX,hY]
  simp only [xyStart,zInput,value_mul,value_const,value_add φ d _ _ hd,value_neg,value_pow,pErr_value φ d hd,map_natCast]
  change _ = φ q * _
  rw [hY]
  simpa only [sub_eq_add_neg] using H
#print axioms actual_four_projective
end D6Tag1ActualProjective

