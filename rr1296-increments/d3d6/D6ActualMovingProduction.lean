import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import D6ActualActive
import D6ActualLowerTerminal
set_option linter.all false
namespace D6ActualMoving
variable {A : Type*} [CommRing A]
def cbErr (x w q : A) := 3*x^2*w+3*q*x*w^2+q^2*w^3
def P (T : A) := 128*T^2-8192
theorem f0 (T x y E q : A) (hd : T = -8*y) (hp : 4*x^3+1-y^2=q*E) :
    (32*x)^3-P T=q*(8192*E) := by
  rw [hd]
  unfold P
  linear_combination 8192*hp
theorem f1 (X x y E q b t : A) (hd : X^3 = -8*b)
    (hp : 4*x^3+1-y^2=q*E) (hb : b*y=1+q*t) :
    (-8*x*X^2)^3-P (X^3)=q*(-8192*(t*(2+q*t)+b^2*E)) := by
  have h' : (X^2)^3=(X^3)^2 := by rw [←pow_mul,←pow_mul]
  have j : b^2*(4*x^3+1)-1=q*(t*(2+q*t)+b^2*E) := by
    linear_combination b^2*hp+(b*y+1+q*t)*hb
  unfold P
  rw [mul_pow,mul_pow,h',hd]
  linear_combination (-8192)*j
theorem f2 (X x y E q b t : A) (hd : (X^3)^2+16*y*X^3+64=0)
    (hp : 4*x^3+1-y^2=q*E) (hb : b*x=1+q*t) :
    (b*X*(8*y+X^3))^3-P (X^3) =
        q*(P (X^3)*cbErr 1 t q-(32*(X^3)^2-2048)*b^3*E) := by
  let T := X^3
  change T^2+16*y*T+64=0 at hd
  have hd0 : (T+8*y)^2=64*(y^2-1) := by linear_combination hd
  have hd1 : 64*T*(T+8*y)=32*T^2-2048 := by linear_combination 32*hd
  have hx : b^3*(y^2-1)=4*(1+q*cbErr 1 t q)-q*b^3*E := by
    unfold cbErr
    linear_combination (-b^3)*hp+4*((b*x)^2+(b*x)*(1+q*t)+(1+q*t)^2)*hb
  have hz : (b*X*(8*y+X^3))^3=(32*T^2-2048)*b^3*(y^2-1) := by
    rw [mul_pow,mul_pow]
    change b^3*T*(8*y+T)^3=_
    calc
      _ = b^3*T*(T+8*y)*(T+8*y)^2 := by ring
      _ = (64*T*(T+8*y))*b^3*(y^2-1) := by rw [hd0]; ring
      _ = _ := by rw [hd1]
  rw [hz]
  change (32*T^2-2048)*b^3*(y^2-1)-P T=q*(P T*cbErr 1 t q-(32*T^2-2048)*b^3*E)
  rw [mul_assoc (32*T^2-2048)]
  rw [hx]
  unfold P
  ring
theorem f3 (X x y E q b t a h f : A) (hd : X^6=64*f) (hf : f=1-4*b)
    (hp : x^3+4-y^2=q*E) (hb : b*(y+2)=1+q*t) (ha : a*f=1+q*h) :
    (-2*x*b*a*X^4)^3-P (X^3) =
      q*(-32768*b*(cbErr 1 h q+(t*(2+q*t-4*b)+E*b^2)*f^2*a^3)) := by
  let U := t*(2+q*t-4*b)+E*b^2
  have hx : x^3*b^2=f+q*U := by
    unfold U
    linear_combination b^2*hp+(b*(y+2)+(1+q*t)-4*b)*hb-hf
  have ha' : a^3*f^3=1+q*cbErr 1 h q := by
    unfold cbErr
    linear_combination ((a*f)^2+(a*f)*(1+q*h)+(1+q*h)^2)*ha
  have h4 : (X^4)^3=(X^6)^2 := by rw [←pow_mul,←pow_mul]
  have h3 : (X^3)^2=X^6 := by rw [←pow_mul]
  unfold P
  rw [mul_pow,h4,h3,hd]
  change (-2*x*b*a)^3*(64*f)^2-(128*(64*f)-8192)=q*(-32768*b*(cbErr 1 h q+U*f^2*a^3))
  linear_combination (-32768*b*f^2*a^3)*hx+(-32768*b)*ha'-8192*hf
#print axioms f0
#print axioms f1
#print axioms f2
#print axioms f3
end D6ActualMoving

namespace D6ActualMoving
open Polynomial AdjoinRoot GammaActualActiveFloor
variable {K : Type*} [CommRing K]

noncomputable def D0 (y : K) : K[X] := X^3+C (8*y)
noncomputable def D1 (b : K) : K[X] := X^3+C (8*b)
noncomputable def D2 (y : K) : K[X] := X^6+C (16*y)*X^3+64
noncomputable def D3 (f : K) : K[X] := X^6-C (64*f)

theorem checkv_exact (D z v : K[X]) (q : K)
    (hm : D.Monic)
    (h : (mk D z)^3 - mk D GammaActualLowerTerminal.P = mk D (C q) * mk D v) :
    (((z%ₘD)^3-GammaActualLowerTerminal.P)%ₘD) = C q*(v%ₘD) := by
  have h1 : mk D ((z%ₘD)^3-GammaActualLowerTerminal.P)=mk D (C q*v) := by
    rw [map_sub,map_pow,remMk D z hm,map_mul]
    exact h
  rw [remEqual D _ _ hm h1,remC D _ hm]
#print axioms checkv_exact
end D6ActualMoving

namespace D6ActualMoving
variable {A : Type*} [CommRing A]
theorem projective_run (k c X Y Z E q b r a d : A)
    (hP : k*X^3+c*(k*Z)^3-Y^2*(k*Z)=q*(k*E)) (hb : b*(k*Z)=1+q*r) :
    let x0:=b*X
    let y0:=b*Y
    let z0:=b*(k*Z)
    let x:=x0+q*a
    let y:=y0+q*d
    k*x^3+c-y^2 = q*(k*b^3*E+k*cbErr x0 a q+c*cbErr z0 (-r) q
                         -(d*(y0+y)-r*y0^2)) := by
  dsimp only
  unfold cbErr
  have hz : b*(k*Z)+q*(-r)=1 := by linear_combination hb
  have hZ : (b*(k*Z)+q*(-r))^3=1 := by rw [hz,one_pow]
  linear_combination b^3*hP - c*hZ + (b*Y)^2*hb
#print axioms projective_run
end D6ActualMoving

namespace D6ActualMoving
open Polynomial AdjoinRoot GammaActualActiveFloor
variable {K : Type*} [CommRing K]
private theorem pushErr (f : K[X]) (x y q : K[X]) :
  mk f (cbErr x y q)=cbErr (mk f x) (mk f y) (mk f q) := by
  simp only [cbErr,map_add,map_mul,map_pow,map_ofNat]
private theorem pushErrC (f : K[X]) (x y q : K) :
  mk f (C (cbErr x y q))=cbErr (mk f (C x)) (mk f (C y)) (mk f (C q)) := by
  simp only [cbErr,map_add,map_mul,map_pow,map_ofNat]
private theorem pushP (f : K[X]) :
  mk f (GammaActualLowerTerminal.P : K[X])=P ((root f)^3) := by
  simp only [GammaActualLowerTerminal.P,P,mk_X,map_sub,map_mul,map_pow,map_ofNat,←pow_mul]
theorem production_zero (x y E q : K) (hp : 4*x^3+1-y^2=q*E) (hm :(D0 y).Monic) :
    let D:= D0 y
    let z:= C (32*x)
    let v:= C (8192*E)
    (((z%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=C q*(v%ₘD) := by
  dsimp only
  apply checkv_exact _ _ _ _ hm
  let m := mk (D0 y)
  have hd : (root (D0 y))^3= -8*m (C y) := by
    have hh := (mk_self : mk (D0 y) (D0 y)=0)
    simp only [D0,map_add,map_pow, map_mul,map_ofNat] at hh
    change (root (D0 y))^3+8*m (C y)=0 at hh
    linear_combination hh
  have hz := congrArg (m.comp C) hp
  simp only [RingHom.comp_apply,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at hz
  simp only [pushP,map_mul,map_ofNat]
  exact f0 _ _ _ _ _ hd hz
theorem production_one (x y E q b t : K) (hp : 4*x^3+1-y^2=q*E)
    (hb : b*y=1+q*t) (hm :(D1 b).Monic) :
    let D:= D1 b
    let z:= C (-8*x)*X^2
    let v:= C (-8192*(t*(2+q*t)+b^2*E))
    (((z%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=C q*(v%ₘD) := by
  dsimp only
  apply checkv_exact _ _ _ _ hm
  let m := mk (D1 b)
  have hd : (root (D1 b))^3= -8*m (C b) := by
    have hh := (mk_self : mk (D1 b) (D1 b)=0)
    simp only [D1,map_add,map_pow,map_mul,map_ofNat] at hh
    change (root (D1 b))^3+8*m (C b)=0 at hh
    linear_combination hh
  have hp' := congrArg (m.comp C) hp
  have hb' := congrArg (m.comp C) hb
  simp only [RingHom.comp_apply,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at hp' hb'
  simp only [pushP,map_mul,map_pow,map_neg,map_add,map_ofNat,mk_X]
  exact f1 _ _ _ _ _ _ _ hd hp' hb'
#print axioms production_zero
#print axioms production_one
end D6ActualMoving

namespace D6ActualMoving
open Polynomial AdjoinRoot GammaActualActiveFloor
variable {K : Type*} [CommRing K]
set_option maxHeartbeats 700000 in
theorem production_two (x y E q b t : K) (hp : 4*x^3+1-y^2=q*E)
    (hb : b*x=1+q*t) (hm :(D2 y).Monic) :
    let D:= D2 y
    let z:= C b*X*(C (8*y)+X^3)
    let v:= GammaActualLowerTerminal.P*C (cbErr 1 t q)-(32*X^6-2048)*C (b^3*E)
    (((z%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=C q*(v%ₘD) := by
  dsimp only
  apply checkv_exact _ _ _ _ hm
  let m := mk (D2 y)
  have hd : ((root (D2 y))^3)^2+16*m (C y)*(root (D2 y))^3+64=0 := by
    have hh := (mk_self : mk (D2 y) (D2 y)=0)
    simp only [D2,map_add,map_pow,map_mul,map_ofNat] at hh
    rw [←pow_mul]
    exact hh
  have hp' := congrArg (m.comp C) hp
  have hb' := congrArg (m.comp C) hb
  simp only [RingHom.comp_apply,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at hp' hb'
  have hp2 := f2 (root (D2 y)) (m (C x)) (m (C y)) (m (C E)) (m (C q)) (m (C b)) (m (C t)) hd hp' hb'
  simp only [pushP,map_mul,map_pow,map_neg,map_add,map_sub,map_ofNat,map_one,pushErrC,mk_X,←pow_mul]
  simp only [←pow_mul] at hp2
  simpa only [mul_assoc] using hp2
theorem production_three (x y E q b t a h f : K) (hp : x^3+4-y^2=q*E)
    (hf : f=1-4*b) (hb : b*(y+2)=1+q*t) (ha : a*f=1+q*h) (hm :(D3 f).Monic) :
    let D:= D3 f
    let z:= C (-2*x*b*a)*X^4
    let v:= C (-32768*b*(cbErr 1 h q+(t*(2+q*t-4*b)+E*b^2)*f^2*a^3))
    (((z%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=C q*(v%ₘD) := by
  dsimp only
  apply checkv_exact _ _ _ _ hm
  let m := mk (D3 f)
  have hd : (root (D3 f))^6=64*m (C f) := by
    have hh := (mk_self : mk (D3 f) (D3 f)=0)
    simp only [D3,map_sub,map_pow,map_mul,map_ofNat] at hh
    change (root (D3 f))^6-64*m (C f)=0 at hh
    linear_combination hh
  have hp' := congrArg (m.comp C) hp
  have hb' := congrArg (m.comp C) hb
  have ha' := congrArg (m.comp C) ha
  have hf' := congrArg (m.comp C) hf
  simp only [RingHom.comp_apply,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at hp' hb' ha' hf'
  have h3 := f3 (root (D3 f)) (m (C x)) (m (C y)) (m (C E)) (m (C q)) (m (C b)) (m (C t)) (m (C a)) (m (C h)) (m (C f)) hd hf' hp' hb' ha'
  simpa only [pushP,map_mul,map_pow,map_neg,map_add,map_sub,map_ofNat,map_one,pushErrC,pushErr,mk_X] using h3
#print axioms production_two
#print axioms production_three
end D6ActualMoving
