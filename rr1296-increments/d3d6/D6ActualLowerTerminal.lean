
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace GammaActualLowerTerminal
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def P : K[X] := 128*X^6-8192
noncomputable def Pe (e : K) : K[X] :=
    C e^5*X+45*C e^4*X^2+1080*C e^3*X^3+14580*C e^2*X^4+104976*C e*X^5+314928*X^6
noncomputable def change36 (e : K) : K[X]→+*K[X] := compRingHom (C (2*e)+36*X)
@[simp] theorem change36_X (e : K) : change36 e X=C (2*e)+36*X := X_comp
@[simp] theorem change36_C (e x : K) : change36 e (C x)=C x := C_comp
theorem change36_P (e : K) (he : e^6=1) : change36 e (P : K[X])=96^3*Pe e := by
  have hh : (C e)^6=(1:K[X]) := by rw [← map_pow,he,map_one]
  unfold P Pe
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,change36_X,change36_C]
  linear_combination 8192*hh
noncomputable def geom (x : K[X]) : ℕ→K[X]
  | 0 => 0
  | n+1 => 1+x*geom x n
theorem geom_factor (q t : K[X]) (n : ℕ) : (1+q*t)^n=1+q*(t*geom (1+q*t) n) := by
   induction n with
   | zero => simp [geom]
   | succ n ih => rw [pow_succ,ih,geom];ring
noncomputable def cubeErr (x d q : K[X]) := 3*x^2*d+3*q*x*d^2+q^2*d^3
theorem cube_transition (x d q : K[X]) : (x+q*d)^3=x^3+q*cubeErr x d q := by unfold cubeErr;ring

theorem actual_rescale_portal (D Z E : K[X]) (q eps h t : K) (hm : D.Monic)
    (heps : eps^6=1) (hh : 6*h=1+q*t)
    (h0 : (Z^3-P)%ₘD=C q*E) :
    let Q := C q
    let H := C h
    let T := C t
    let DXL := change36 eps D-36^9*X^9
    let ZX := change36 eps Z
    let RX := change36 eps ((Z^3-P)/ₘ D)
    let EX := change36 eps E
    let Zf := (81*H^5)*ZX
    let Df := H^18*DXL+X^9
    let Ef := ((81*H^5)^3*(EX-(T*geom (1+Q*T) 18)*DXL*RX) +
       Pe eps*cubeErr 1 (T*geom (1+Q*T) 5) Q)
    Zf^3-Pe eps=Df*(36^9*(81*H^5)^3*RX)+Q*Ef := by
  dsimp only
  let Q := C q
  let H := C h
  let T := C t
  let DXL := change36 eps D-36^9*X^9
  let ZX := change36 eps Z
  let RX := change36 eps ((Z^3-P)/ₘ D)
  let EX := change36 eps E
  let s := 81*H^5
  let j18 := T*geom (1+Q*T) 18
  let j5 := T*geom (1+Q*T) 5
  have hv : 6*H=1+Q*T := by
    simpa only [map_mul,map_add,map_ofNat,map_one] using congrArg (C:K→+*K[X]) hh
  have h18 : 36^9*H^18=1+Q*j18 := by
    calc
      _ = (6*H)^18 := by ring
      _ = _ := by rw [hv,geom_factor]
  have h5 : 96*s=1+Q*j5 := by
    calc
      _ = (6*H)^5 := by unfold s;ring
      _ = _ := by rw [hv,geom_factor]
  have hE : (96*s)^3=1+Q*cubeErr 1 j5 Q := by
    rw [h5,cube_transition]
    simp only [one_pow,mul_comm Q]
  have hD : DXL+36^9*X^9=36^9*(H^18*DXL+X^9)-Q*j18*DXL := by
    linear_combination -DXL*h18
  have hsrc0 := modByMonic_add_div (Z^3-P) D
  rw [h0] at hsrc0
  have hsrc := congrArg (change36 eps) hsrc0
  simp only [map_add,map_sub,map_mul,map_pow,change36_P eps heps] at hsrc
  have hsrc' : ZX^3-96^3*Pe eps=(DXL+36^9*X^9)*RX+Q*EX := by
    have hc : change36 eps D=DXL+36^9*X^9 := by unfold DXL;ring
    rw [hc] at hsrc
    simpa only [ZX,RX,EX,Q,change36_C,add_comm] using hsrc.symm
  change (s*ZX)^3-Pe eps=(H^18*DXL+X^9)*(36^9*s^3*RX)+Q*(s^3*(EX-j18*DXL*RX)+Pe eps*cubeErr 1 j5 Q)
  linear_combination s^3*hsrc'+Pe eps*hE+s^3*RX*hD

theorem actual_centered_portal (D Z E dx dy P0 : K[X]) (q : K) (hm : D.Monic)
    (h0 : (Z^3-P0)%ₘD=C q*E)
    (hn : (D+C q*dx).Monic) :
    let H := (Z^3-P0)/ₘD
    ((Z+C q*dy)^3-P0)%ₘ(D+C q*dx)=
      C q*((E+cubeErr Z dy (C q)-dx*H)%ₘ(D+C q*dx)) := by
  dsimp only
  let Q := C q
  let H := (Z^3-P0)/ₘ D
  let Dt := D+Q*dx
  let E0 := E+cubeErr Z dy Q-dx*H
  have h := modByMonic_add_div (Z^3-P0) D
  rw [h0] at h
  have he : (Z+Q*dy)^3-P0=Dt*H+Q*E0 := by
    rw [cube_transition]
    dsimp only [Dt,E0]
    change Q*E+D*H=Z^3-P0 at h
    linear_combination -h
  rw [he]
  have Hmk : AdjoinRoot.mk Dt (Dt*H+Q*E0)=AdjoinRoot.mk Dt (Q*E0) := by simp
  have Hrem := congrArg (AdjoinRoot.modByMonicHom hn) Hmk
  change (Dt*H+Q*E0)%ₘ Dt=(Q*E0)%ₘ Dt at Hrem
  rw [Hrem]
  let r := AdjoinRoot.mk Dt
  let m := AdjoinRoot.modByMonicHom hn
  change m (r (C q*E0))=C q*m (r E0)
  rw [map_mul,AdjoinRoot.mk_C]
  have sm : AdjoinRoot.of Dt q*r E0=q • r E0 := by rw [Algebra.smul_def];rfl
  rw [sm,m.map_smul,Polynomial.smul_eq_C_mul]
#print axioms GammaActualLowerTerminal.change36_P
#print axioms GammaActualLowerTerminal.actual_rescale_portal
#print axioms GammaActualLowerTerminal.actual_centered_portal
end GammaActualLowerTerminal
