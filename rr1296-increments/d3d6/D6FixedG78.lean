import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GammaFixedSupportLift
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def f (A B Cc Z : K[X]) := A+B*Z+Cc*Z^2
noncomputable def norm3 (P A B Cc : K[X]) := A^3+P*(B^3+P*Cc^3)-C 3*P*A*B*Cc
theorem lift_cubic (P Z D E w J : K[X])
    (hE : P-Z^3=D*E) (hw : C 3*Z^2*w=1+D*J) :
    D^2 ∣ P-(Z+D*w*E)^3 := by
  refine ⟨-(J*E+C 3*Z*(w*E)^2+D*(w*E)^3),?_⟩
  have h3 : C (3:K)=(3:K[X]) := map_ofNat (C : K →+* K[X]) _
  rw [h3] at hw ⊢
  linear_combination hE - D*E*hw

theorem evaluate_lift (A B Cc Z D w E U V : K[X])
    (hU : f A B Cc Z=D*U)
    (hV : U+w*E*(B+C 2*Cc*Z)=D*V) :
    D^2 ∣ f A B Cc (Z+D*w*E) := by
  refine ⟨V+Cc*(w*E)^2,?_⟩
  unfold f at hU ⊢
  have h2 : C (2:K)=(2:K[X]) := map_ofNat (C : K →+* K[X]) _
  rw [h2] at hV
  linear_combination hU + D*hV

theorem norm_from_lift (P A B Cc Z D : K[X])
    (hE : D^2 ∣ P-Z^3) (hF : D^2 ∣ f A B Cc Z) :
    D^2 ∣ norm3 P A B Cc := by
  rcases hE with ⟨E,hE⟩
  rcases hF with ⟨V,hF⟩
  refine ⟨V*(A^2+(B*Z)^2+(Cc*Z^2)^2-A*(B*Z)-A*(Cc*Z^2)-(B*Z)*(Cc*Z^2))+
      E*(B^3+(P+Z^3)*Cc^3-C 3*A*B*Cc),?_⟩
  unfold f at hF
  unfold norm3
  have h3 : C (3:K)=(3:K[X]) := map_ofNat (C : K →+* K[X]) _
  rw [h3]
  linear_combination (A^2+(B*Z)^2+(Cc*Z^2)^2-A*(B*Z)-A*(Cc*Z^2)-(B*Z)*(Cc*Z^2))*hF+
      (B^3+(P+Z^3)*Cc^3-3*A*B*Cc)*hE

theorem actual_fixed_double_from_rows (P A B Cc Z D E w J U V : K[X])
    (hE : P-Z^3=D*E) (hw : C 3*Z^2*w=1+D*J)
    (hU : f A B Cc Z=D*U) (hV : U+w*E*(B+C 2*Cc*Z)=D*V) :
    D^2 ∣ norm3 P A B Cc :=
  norm_from_lift P A B Cc (Z+D*w*E) D (lift_cubic P Z D E w J hE hw)
    (evaluate_lift A B Cc Z D w E U V hU hV)
#print axioms GammaFixedSupportLift.actual_fixed_double_from_rows
end GammaFixedSupportLift

namespace GammaActualG7G8
open Polynomial GammaFixedSupportLift
variable {K : Type*} [CommRing K]
noncomputable def P : K[X] := 128*X^6-8192
noncomputable def E (u : K[X]) : K[X] := (96 * u^2 * X^5) + (96 * u^1 * X^5) + (96 * u^0 * X^5) + (672 * u^2 * X^4) + (960 * u^1 * X^4) + (1152 * u^0 * X^4) + (3264 * u^2 * X^3) + (4032 * u^1 * X^3) + (5376 * u^0 * X^3) + (8448 * u^2 * X^2) + (10368 * u^1 * X^2) + (13056 * u^0 * X^2) + (11520 * u^2 * X^1) + (14592 * u^1 * X^1) + (18432 * u^0 * X^1) + (7680 * u^2 * X^0) + (9216 * u^1 * X^0) + (12288 * u^0 * X^0)
noncomputable def wN (u : K[X]) : K[X] := (-1 * u^2 * X^3) + (-1 * u^1 * X^3) + (2 * u^0 * X^3) + (2 * u^2 * X^2) + (-4 * u^0 * X^2) + (-4 * u^2 * X^1) + (4 * u^0 * X^1) + (8 * u^1 * X^0) + (8 * u^0 * X^0)
noncomputable def jN (u : K[X]) : K[X] := (24 * u^2 * X^5) + (-96 * u^1 * X^5) + (-48 * u^0 * X^5) + (-192 * u^2 * X^4) + (-384 * u^0 * X^4) + (-576 * u^2 * X^3) + (-672 * u^1 * X^3) + (-288 * u^0 * X^3) + (384 * u^2 * X^2) + (-384 * u^1 * X^2) + (1920 * u^2 * X^1) + (2304 * u^1 * X^1) + (3072 * u^0 * X^1) + (5376 * u^2 * X^0) + (5376 * u^1 * X^0) + (8448 * u^0 * X^0)
noncomputable def vN (u : K[X]) : K[X] := (53335 * u^2 * X^3) + (52805 * u^1 * X^3) + (88372 * u^0 * X^3) + (218385 * u^2 * X^2) + (272730 * u^1 * X^2) + (336201 * u^0 * X^2) + (567502 * u^2 * X^1) + (643920 * u^1 * X^1) + (905364 * u^0 * X^1) + (509526 * u^2 * X^0) + (700174 * u^1 * X^0) + (894592 * u^0 * X^0)
noncomputable def kN (u : K[X]) : K[X] := (213340 * u^2 * X^2) + (211220 * u^1 * X^2) + (353488 * u^0 * X^2) + (591186 * u^2 * X^1) + (700836 * u^1 * X^1) + (920244 * u^0 * X^1) + (1052146 * u^2 * X^0) + (1029738 * u^1 * X^0) + (1656996 * u^0 * X^0)
noncomputable def D (u : K[X]) : K[X] := (((8*u^2))*X^0) + (((4*u^2)+(8*u^1)+(8*u^0))*X^1) + (((2*u^2)+(4*u^1)+(8*u^0))*X^2) + (((2*u^2)+(2*u^1))*X^3) + (((1*u^0))*X^4)
noncomputable def Z (u : K[X]) : K[X] := (-2 * u^2 * X^3) + (-4 * u^0 * X^3) + (-8 * u^2 * X^2) + (-12 * u^1 * X^2) + (-8 * u^0 * X^2) + (-16 * u^2 * X^1) + (-24 * u^1 * X^1) + (-32 * u^0 * X^1) + (-16 * u^2 * X^0) + (-16 * u^1 * X^0) + (-32 * u^0 * X^0)
noncomputable def Dp (u : K[X]) : K[X] := (((4*u^2)+(8*u^1)+(8*u^0))*X^0) + (((4*u^2)+(8*u^1)+(16*u^0))*X^1) + (((6*u^2)+(6*u^1))*X^2) + (((4*u^0))*X^3)
set_option maxHeartbeats 1000000 in
theorem E_exact (u : K[X]) (hu : u^3=2) : P-(Z u)^3=D u*E u := by
  unfold P Z D E
  linear_combination ((8 * u^3 * X^9) + (48 * u^1 * X^9) + (16 * u^0 * X^9) + (96 * u^3 * X^8) + (144 * u^2 * X^8) + (288 * u^1 * X^8) + (384 * u^0 * X^8) + (576 * u^3 * X^7) + (1440 * u^2 * X^7) + (2016 * u^1 * X^7) + (1920 * u^0 * X^7) + (2240 * u^3 * X^6) + (7104 * u^2 * X^6) + (9024 * u^1 * X^6) + (7360 * u^0 * X^6) + (6144 * u^3 * X^5) + (22272 * u^2 * X^5) + (28800 * u^1 * X^5) + (23040 * u^0 * X^5) + (12288 * u^3 * X^4) + (47616 * u^2 * X^4) + (65280 * u^1 * X^4) + (52224 * u^0 * X^4) + (17920 * u^3 * X^3) + (70656 * u^2 * X^3) + (90624 * u^1 * X^3) + (78848 * u^0 * X^3) + (18432 * u^3 * X^2) + (70656 * u^2 * X^2) + (64512 * u^1 * X^2) + (61440 * u^0 * X^2) + (12288 * u^3 * X^1) + (43008 * u^2 * X^1) + (4096 * u^3 * X^0) + (12288 * u^2 * X^0) + (-24576 * u^1 * X^0) + (-12288 * u^0 * X^0))*hu
set_option maxHeartbeats 1000000 in
theorem wN_exact (u : K[X]) (hu : u^3=2) : 3*(Z u)^2*wN u=24576+D u*jN u := by
  unfold Z D wN jN
  linear_combination ((-12 * u^3 * X^9) + (-12 * u^2 * X^9) + (-24 * u^1 * X^9) + (-72 * u^0 * X^9) + (-72 * u^3 * X^8) + (-240 * u^2 * X^8) + (-240 * u^1 * X^8) + (-288 * u^0 * X^8) + (-240 * u^3 * X^7) + (-960 * u^2 * X^7) + (-1296 * u^1 * X^7) + (-1008 * u^0 * X^7) + (-576 * u^3 * X^6) + (-2208 * u^2 * X^6) + (-2976 * u^1 * X^6) + (-2688 * u^0 * X^6) + (-1152 * u^3 * X^5) + (-3456 * u^2 * X^5) + (-5568 * u^1 * X^5) + (-3840 * u^0 * X^5) + (-2304 * u^3 * X^4) + (-3840 * u^2 * X^4) + (-4992 * u^1 * X^4) + (-2304 * u^0 * X^4) + (-3840 * u^3 * X^3) + (-3840 * u^2 * X^3) + (-3840 * u^1 * X^3) + (3072 * u^0 * X^3) + (-4608 * u^3 * X^2) + (1536 * u^1 * X^2) + (21504 * u^0 * X^2) + (-3072 * u^3 * X^1) + (6144 * u^2 * X^1) + (-6144 * u^1 * X^1) + (3072 * u^0 * X^1) + (6144 * u^2 * X^0) + (-24576 * u^1 * X^0))*hu
set_option maxHeartbeats 1000000 in
theorem vN_exact (u : K[X]) (hu : u^3=2) : Dp u*vN u=4434736+D u*kN u := by
  unfold Dp D vN kN
  linear_combination ((-106670 * u^1 * X^5) + (-212280 * u^0 * X^5) + (-85402 * u^1 * X^4) + (-275254 * u^0 * X^4) + (351868 * u^1 * X^3) + (262648 * u^0 * X^3) + (24948 * u^1 * X^2) + (1721244 * u^0 * X^2) + (-4629960 * u^1 * X^1) + (-4150208 * u^0 * X^1) + (-6379064 * u^1 * X^0) + (-1361000 * u^0 * X^0))*hu
theorem Dp_actual (u : K) : (D (C u)).derivative=Dp (C u) := by
  unfold D Dp
  simp only [← map_ofNat (C : K→+* K[X]), ← map_pow, ← map_mul, ← map_add,
    derivative_add, derivative_C_mul, derivative_X_pow]
  simp only [map_zero,map_one,zero_mul,mul_zero,one_mul,mul_one,derivative_X_pow]
  simp only [map_mul,map_add,C_0,C_1, C_ofNat, zero_mul,mul_zero,mul_one,one_mul,
    derivative_X_pow, map_natCast]
  ring_nf
  simp only [C_1,mul_one,derivative_X_pow,map_natCast]
  ring

theorem actual_tangent_to_second_row (P A B Cc Z D E U t w J v k : K[X])
    (hE : P-Z^3=D*E) (hU : f A B Cc Z=D*U)
    (hw : 3*Z^2*w=1+D*J)
    (hv : D.derivative*v=1+D*k)
    (ht : 3*Z^2*(A.derivative+B.derivative*Z+Cc.derivative*Z^2)+
       P.derivative*(B+2*Cc*Z)=D*t) :
    D ∣ U+w*E*(B+2*Cc*Z) := by
  let Bz := B+2*Cc*Z
  let Y := 3*Z^2*U+E*Bz
  have hE' : P.derivative-3*Z^2*Z.derivative=D.derivative*E+D*E.derivative := by
    have H := congrArg Polynomial.derivative hE
    simp only [derivative_sub, derivative_mul, derivative_pow, map_natCast] at H
    linear_combination H
  have hU' : A.derivative+B.derivative*Z+Cc.derivative*Z^2+Bz*Z.derivative=
      D.derivative*U+D*U.derivative := by
    unfold f at hU
    have H := congrArg Polynomial.derivative hU
    simp only [derivative_add, derivative_mul, derivative_pow, map_natCast] at H
    dsimp only [Bz]
    linear_combination H
  let V := t-(3*Z^2*U.derivative+E.derivative*Bz)
  have hV : D.derivative*Y=D*V := by
    dsimp only [Y,V,Bz]
    linear_combination ht-3*Z^2*hU'-(B+2*Cc*Z)*hE'
  have hW : Y=D*(v*V-k*Y) := by
    linear_combination v*hV-Y*hv
  refine ⟨w*(v*V-k*Y)-J*U,?_⟩
  dsimp only [Y,Bz] at *
  linear_combination w*hW-U*hw

set_option maxHeartbeats 2000000 in
theorem actual_G7_second_order {L : Type*} [Field L] [CharZero L] (u : L) (hu : u^3=2) (A B Cc U t : L[X])
    (hU : f A B Cc (Z (C u))=D (C u)*U)
    (ht : 3*(Z (C u))^2*(A.derivative+B.derivative*(Z (C u))+Cc.derivative*(Z (C u))^2)+
       (P : L[X]).derivative*(B+2*Cc*(Z (C u)))=D (C u)*t) :
    (D (C u))^2 ∣ norm3 P A B Cc := by
  let a : L[X] := C ((24576:L)⁻¹)
  let b : L[X] := C ((4434736:L)⁻¹)
  let d := D (C u)
  let z := Z (C u)
  let E0 := E (C u)
  have hx : (C u)^3=2 := by
    simpa only [map_pow, map_ofNat] using congrArg (C : L→+* L[X]) hu
  have hE : P-z^3=d*E0 := E_exact _ hx
  have ha : (24576:L[X])*a=1 := by
    change (24576:L[X])*C ((24576:L)⁻¹)=1
    rw [← map_ofNat (C : L→+* L[X]) 24576, ← map_mul, mul_inv_cancel₀ (by norm_num : (24576:L)≠0), map_one]
  have hb : (4434736:L[X])*b=1 := by
    change (4434736:L[X])*C ((4434736:L)⁻¹)=1
    rw [← map_ofNat (C : L→+* L[X]) 4434736, ← map_mul, mul_inv_cancel₀ (by norm_num : (4434736:L)≠0), map_one]
  let w := wN (C u)*a
  let J := jN (C u)*a
  let v := vN (C u)*b
  let k := kN (C u)*b
  have hw : 3*z^2*w=1+d*J := by
    dsimp only [z,w,J,d]
    linear_combination a*wN_exact _ hx+ha
  have hv : d.derivative*v=1+d*k := by
    dsimp only [d,v,k]
    rw [Dp_actual]
    linear_combination b*vN_exact _ hx+hb
  obtain ⟨V,hV⟩ := actual_tangent_to_second_row P A B Cc z d E0 U t w J v k hE hU hw hv ht
  rw [← map_ofNat (C : L→+* L[X]) 2] at hV
  rw [← map_ofNat (C : L→+* L[X]) 3] at hw
  exact actual_fixed_double_from_rows P A B Cc z d E0 w J U V hE hw hU hV

#print axioms GammaActualG7G8.actual_G7_second_order
#print axioms GammaActualG7G8.E_exact
#print axioms GammaActualG7G8.wN_exact
#print axioms GammaActualG7G8.vN_exact

noncomputable def reflectX : K[X]→+*K[X] := compRingHom (-X)
@[simp] theorem reflectX_C (u : K) : reflectX (C u)=C u := C_comp
@[simp] theorem reflectX_X : reflectX (X:K[X])=-X := X_comp
@[simp] theorem reflectX_involution (a : K[X]) : reflectX (reflectX a)=a := by
  change (a.comp (-X)).comp (-X) = a
  rw [comp_assoc]
  change a.comp (reflectX (-X))=a
  rw [map_neg,reflectX_X,neg_neg,comp_X]
theorem reflectX_derivative (a : K[X]) : (reflectX a).derivative= -reflectX a.derivative := by
  change (a.comp (-X)).derivative= -(a.derivative.comp (-X))
  rw [derivative_comp,derivative_neg,derivative_X]
  ring
@[simp] theorem reflectX_P : reflectX (P : K[X])=P := by
  unfold P
  simp only [map_sub,map_mul,map_pow,map_ofNat,reflectX_X]
  ring
theorem reflectX_P_derivative : reflectX (P : K[X]).derivative= -(P : K[X]).derivative := by
  have h := reflectX_derivative (P : K[X])
  rw [reflectX_P] at h
  linear_combination h
set_option maxHeartbeats 2000000 in
theorem actual_G8_second_order {L : Type*} [Field L] [CharZero L] (u : L) (hu : u^3=2)
    (A B Cc U t : L[X])
    (hU : f A B Cc (reflectX (Z (C u)))=reflectX (D (C u))*U)
    (ht : 3*(reflectX (Z (C u)))^2*(A.derivative+B.derivative*reflectX (Z (C u))+
      Cc.derivative*(reflectX (Z (C u)))^2)+(P : L[X]).derivative*(B+2*Cc*reflectX (Z (C u)))=
      reflectX (D (C u))*t) :
    (reflectX (D (C u)))^2 ∣ norm3 P A B Cc := by
  have hU' := congrArg (reflectX : L[X]→+*L[X]) hU
  unfold f at hU'
  simp only [map_add,map_mul,map_pow,reflectX_involution] at hU'
  have ht' := congrArg (reflectX : L[X]→+*L[X]) ht
  simp only [map_add,map_mul,map_pow,map_ofNat,reflectX_involution,reflectX_P_derivative] at ht'
  have ht'' : 3*(Z (C u))^2*((reflectX A).derivative+(reflectX B).derivative*Z (C u)+
      (reflectX Cc).derivative*(Z (C u))^2)+(P : L[X]).derivative*(reflectX B+2*reflectX Cc*Z (C u))=
      D (C u)*(-reflectX t) := by
    simp only [reflectX_derivative]
    linear_combination -ht'
  obtain ⟨H,h⟩ := actual_G7_second_order u hu (reflectX A) (reflectX B) (reflectX Cc)
     (reflectX U) (-reflectX t) hU' ht''
  refine ⟨reflectX H,?_⟩
  have hh := congrArg (reflectX : L[X]→+*L[X]) h
  unfold norm3 at hh ⊢
  simpa only [map_add,map_mul,map_pow,map_sub,reflectX_P,reflectX_involution,reflectX_C] using hh
#print axioms GammaActualG7G8.actual_G8_second_order
end GammaActualG7G8


namespace GammaIntegralJetRows
variable {K : Type*} [CommRing K]
def oldValue (s z : K) (a b : ℕ) := s^a*z^b
def oldTang (s z : K) (a b : ℕ) :=
  2*(a:K)*s^(a-1)*z^(b+2)+(b:K)*s^(a+5)*z^(b-1)
def newTang (x w : K) (a b : ℕ) :=
  3*w^2*(a:K)*x^(a-1)*w^b+768*x^5*(b:K)*x^a*w^(b-1)
theorem actual_value_scaled (s z : K) (a b : ℕ) :
    oldValue (2*s) (32*z) a b=(2:K)^a*32^b*oldValue s z a b := by
  unfold oldValue
  rw [mul_pow,mul_pow];ring
theorem actual_tangent_scaled (s z : K) (a b : ℕ) :
    newTang (2*s) (32*z) a b=768*((2:K)^a*32^b)*oldTang s z a b := by
  unfold newTang oldTang
  cases a <;> cases b <;> simp only [Nat.succ_sub_one, Nat.cast_zero,Nat.cast_succ,
    Nat.zero_sub, pow_zero,zero_mul,mul_zero,zero_add,add_zero,
    mul_pow, pow_succ, pow_add] <;> ring

theorem actual_tangent_fold (s z : K) (v : ℕ→ℕ×ℕ) (c w : ℕ→K)
    (nn : ℕ) (h : ∀j<nn, c j*((2:K)^(v j).1*32^(v j).2)=w j) :
    (∑ j ∈ Finset.range nn,c j* newTang (2*s) (32*z) (v j).1 (v j).2) =
      768*(∑ j ∈ Finset.range nn,w j*oldTang s z (v j).1 (v j).2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [actual_tangent_scaled]
  have hj' := h j (Finset.mem_range.mp hj)
  linear_combination (768 * oldTang s z (v j).1 (v j).2)*hj'
#print axioms GammaIntegralJetRows.actual_value_scaled
#print axioms GammaIntegralJetRows.actual_tangent_scaled
#print axioms GammaIntegralJetRows.actual_tangent_fold

section Bind
open Polynomial
variable {ι : Type*} [Fintype ι]
noncomputable def pack (ab : ι→ℕ×ℕ) (c : ι→K) (b : ℕ) : K[X] :=
  ∑ i, if (ab i).2=b then C (c i)*X^(ab i).1 else 0
theorem actual_eval_pack (ab : ι→ℕ×ℕ) (c : ι→K) (Z : K[X]) (h : ∀i,(ab i).2≤2) :
    pack ab c 0 + pack ab c 1*Z+pack ab c 2*Z^2 =
      ∑ i, C (c i)*oldValue (X:K[X]) Z (ab i).1 (ab i).2 := by
  simp only [pack,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h0 := h j
  interval_cases hh : (ab j).2 <;> simp [hh,oldValue] <;> ring
theorem actual_tangent_pack (ab : ι→ℕ×ℕ) (c : ι→K) (Z : K[X]) (h : ∀i,(ab i).2≤2) :
    3*Z^2*((pack ab c 0).derivative+(pack ab c 1).derivative*Z+(pack ab c 2).derivative*Z^2)+
      768*X^5*(pack ab c 1+2*pack ab c 2*Z) =
      ∑ i, C (c i)*newTang (X:K[X]) Z (ab i).1 (ab i).2 := by
  simp only [pack, derivative_sum,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h0 := h j
  interval_cases hh : (ab j).2 <;> simp [hh,newTang,derivative_C_mul,derivative_X_pow] <;> ring

theorem actual_old_quartic_rows_bind (D Z : K[X]) (ab : ι→ℕ×ℕ) (c : ι→K) (old : ι→AdjoinRoot D)
    (s z : AdjoinRoot D)
    (hx : AdjoinRoot.mk D X=2*s)
    (hZ : AdjoinRoot.mk D Z=32*z)
    (hc : ∀i,AdjoinRoot.mk D (C (c i))*((2:AdjoinRoot D)^(ab i).1*32^(ab i).2)=old i)
    (hb : ∀i,(ab i).2≤2)
    (hV : ∑i, old i * oldValue s z (ab i).1 (ab i).2=0)
    (hT : ∑i, old i * oldTang s z (ab i).1 (ab i).2=0) :
    D ∣ (pack ab c 0 + pack ab c 1*Z+pack ab c 2*Z^2) ∧
    D ∣ (3*Z^2*((pack ab c 0).derivative+(pack ab c 1).derivative*Z+(pack ab c 2).derivative*Z^2)+
      768*X^5*(pack ab c 1+2*pack ab c 2*Z)) := by
  have cval (i : ι) :
      AdjoinRoot.mk D (C (c i)*oldValue (X:K[X]) Z (ab i).1 (ab i).2) =
      old i*oldValue s z (ab i).1 (ab i).2 := by
    unfold oldValue
    rw [map_mul,map_mul,map_pow,map_pow,hx,hZ]
    have h := actual_value_scaled s z (ab i).1 (ab i).2
    unfold oldValue at h
    rw [h,←mul_assoc,hc]
  have ctan (i : ι) :
      AdjoinRoot.mk D (C (c i)*newTang (X:K[X]) Z (ab i).1 (ab i).2) =
      768*(old i*oldTang s z (ab i).1 (ab i).2) := by
    rw [map_mul]
    have h : AdjoinRoot.mk D (newTang (X:K[X]) Z (ab i).1 (ab i).2) =
        newTang (2*s) (32*z) (ab i).1 (ab i).2 := by
      unfold newTang
      simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,hx,hZ]
    rw [h,actual_tangent_scaled]
    linear_combination (768*oldTang s z (ab i).1 (ab i).2)*(hc i)
  constructor
  · rw [actual_eval_pack ab c Z hb,←AdjoinRoot.mk_eq_zero,map_sum]
    simpa only [cval] using hV
  · rw [actual_tangent_pack ab c Z hb,←AdjoinRoot.mk_eq_zero,map_sum]
    simp only [ctan,←Finset.mul_sum,hT,mul_zero]
#print axioms GammaIntegralJetRows.actual_old_quartic_rows_bind
end Bind
end GammaIntegralJetRows

namespace GammaActualQuarticChartFixed
open Polynomial GammaIntegralJetRows GammaFixedSupportLift GammaActualG7G8
variable {L : Type*} [Field L] [CharZero L] {ι : Type*} [Fintype ι]
noncomputable def oldCoordinate (D0 : L[X]) : AdjoinRoot D0 :=
  AdjoinRoot.mk D0 X * AdjoinRoot.of D0 ((2:L)⁻¹)
noncomputable def oldW (D0 Z0 : L[X]) : AdjoinRoot D0 :=
  AdjoinRoot.mk D0 Z0 * AdjoinRoot.of D0 ((32:L)⁻¹)
noncomputable def oldWeight (D0 : L[X]) (ab : ι→ℕ×ℕ) (c : ι→L) (i : ι) : AdjoinRoot D0 :=
  AdjoinRoot.mk D0 (C (c i))*((2:AdjoinRoot D0)^(ab i).1*32^(ab i).2)
theorem scaledUnit (D0 : L[X]) (k : L) (hk : k≠0) (z : AdjoinRoot D0) :
    AdjoinRoot.of D0 k * (z * AdjoinRoot.of D0 k⁻¹)=z := by
  rw [mul_comm z,←mul_assoc,←map_mul,mul_inv_cancel₀ hk,map_one,one_mul]
theorem oldCoordinate_exact (D0 : L[X]) : AdjoinRoot.mk D0 X=2*oldCoordinate D0 := by
  unfold oldCoordinate
  simpa only [map_ofNat] using (scaledUnit D0 2 (by norm_num) (AdjoinRoot.mk D0 X)).symm
theorem oldW_exact (D0 Z0 : L[X]) : AdjoinRoot.mk D0 Z0=32*oldW D0 Z0 := by
  unfold oldW
  simpa only [map_ofNat] using (scaledUnit D0 32 (by norm_num) (AdjoinRoot.mk D0 Z0)).symm
theorem sourceP_deriv : (P:L[X]).derivative=768*X^5 := by
  unfold P
  rw [←map_ofNat (C:L→+*L[X]) 128,←map_ofNat (C:L→+*L[X]) 8192,
    derivative_sub,derivative_C_mul,derivative_C,sub_zero,derivative_X_pow]
  change C (128:L)*(C (6:L)*X^5)=_
  rw [map_ofNat,map_ofNat]
  ring
theorem fixed_quartic_local (u : L) (hu : u^3=2) (reflected : Bool)
    (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀i,(ab i).2≤2)
    (hV : let D0 := if reflected then reflectX (D (C u)) else D (C u)
          let Z0 := if reflected then reflectX (Z (C u)) else Z (C u)
          ∑i, oldWeight D0 ab c i*oldValue (oldCoordinate D0) (oldW D0 Z0) (ab i).1 (ab i).2=0)
    (hT : let D0 := if reflected then reflectX (D (C u)) else D (C u)
          let Z0 := if reflected then reflectX (Z (C u)) else Z (C u)
          ∑i, oldWeight D0 ab c i*oldTang (oldCoordinate D0) (oldW D0 Z0) (ab i).1 (ab i).2=0) :
    ((if reflected then reflectX (D (C u)) else D (C u)))^2 ∣
       norm3 P (pack ab c 0) (pack ab c 1) (pack ab c 2) := by
  let D0 := if reflected then reflectX (D (C u)) else D (C u)
  let Z0 := if reflected then reflectX (Z (C u)) else Z (C u)
  have ⟨hV',hT'⟩ := actual_old_quartic_rows_bind D0 Z0 ab c (oldWeight D0 ab c) (oldCoordinate D0)
     (oldW D0 Z0) (oldCoordinate_exact D0) (oldW_exact D0 Z0) (by intro i;rfl) hb hV hT
  obtain ⟨U,hU⟩ := hV'
  obtain ⟨t,ht⟩ := hT'
  rw [←sourceP_deriv] at ht
  cases reflected
  · simp only [D0,Z0,Bool.false_eq_true,if_false] at hU ht
    exact actual_G7_second_order u hu _ _ _ U t (by unfold f; simpa only [mul_comm] using hU) ht
  · simp only [D0,Z0,if_true] at hU ht
    exact actual_G8_second_order u hu _ _ _ U t (by unfold f; simpa only [mul_comm] using hU) ht
#print axioms GammaActualQuarticChartFixed.fixed_quartic_local

noncomputable def masterValueEntry (D0 Z0 : L[X]) (hm : D0.Monic) (ab : ι→ℕ×ℕ)
    (r : Fin D0.natDegree) (j : ι) : L :=
  (AdjoinRoot.modByMonicHom hm (oldValue (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2)).coeff r.val
noncomputable def masterTangentEntry (D0 Z0 : L[X]) (hm : D0.Monic) (ab : ι→ℕ×ℕ)
    (r : Fin D0.natDegree) (j : ι) : L :=
  (AdjoinRoot.modByMonicHom hm (oldTang (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2)).coeff r.val
theorem oldWeight_exact (D0 : L[X]) (ab : ι→ℕ×ℕ) (c : ι→L) (j : ι) :
    oldWeight D0 ab c j=AdjoinRoot.of D0 (c j*((2:L)^(ab j).1*32^(ab j).2)) := by
  unfold oldWeight
  simp only [AdjoinRoot.mk_C,map_mul,map_pow,map_ofNat]
theorem master_rows_give_zeros (D0 Z0 : L[X]) (hm : D0.Monic) (ab : ι→ℕ×ℕ) (c : ι→L)
    (hV : ∀r,∑j, (c j*((2:L)^(ab j).1*32^(ab j).2)) * masterValueEntry D0 Z0 hm ab r j=0)
    (hT : ∀r,∑j, (c j*((2:L)^(ab j).1*32^(ab j).2)) * masterTangentEntry D0 Z0 hm ab r j=0) :
    (∑j,oldWeight D0 ab c j*oldValue (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2=0) ∧
    (∑j,oldWeight D0 ab c j*oldTang (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2=0) := by
  have hk (g : ι→AdjoinRoot D0)
      (h : ∀r:Fin D0.natDegree,∑j, (c j*((2:L)^(ab j).1*32^(ab j).2))*(AdjoinRoot.modByMonicHom hm (g j)).coeff r.val=0) :
      ∑j,oldWeight D0 ab c j*g j=0 := by
    apply (AdjoinRoot.powerBasisAux' hm).repr.injective
    ext r
    rw [map_zero,Finsupp.zero_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    simp_rw [oldWeight_exact, ← show ∀(k:L)(y:AdjoinRoot D0),
      k • y = AdjoinRoot.of D0 k*y from fun k y => Algebra.smul_def k y]
    simp only [map_sum,map_smul,finsetSum_coeff,coeff_smul,smul_eq_mul]
    exact h r
  exact ⟨hk _ hV,hk _ hT⟩

#print axioms GammaActualQuarticChartFixed.master_rows_give_zeros

noncomputable def oldD (D0 : L[X]) : L[X] := C ((16:L)⁻¹) * D0.comp (C 2*X)
noncomputable def oldZ (Z0 : L[X]) : L[X] := C ((32:L)⁻¹) * Z0.comp (C 2*X)
theorem eval_at_old_coordinate (D0 g : L[X]) :
    (g.comp (C 2*X)).eval₂ (AdjoinRoot.of D0) (oldCoordinate D0)=AdjoinRoot.mk D0 g := by
  rw [eval₂_comp,eval₂_mul,eval₂_C,eval₂_X, map_ofNat,←oldCoordinate_exact]
  change g.eval₂ (AdjoinRoot.of D0) (AdjoinRoot.root D0)=_
  exact AdjoinRoot.aeval_eq (f:=D0) g
theorem oldD_root_vanish (D0 : L[X]) :
    (oldD D0).eval₂ (AdjoinRoot.of D0) (oldCoordinate D0)=0 := by
  unfold oldD
  rw [eval₂_mul,eval₂_C,eval_at_old_coordinate,AdjoinRoot.mk_self,mul_zero]
noncomputable def scaleMap (D0 : L[X]) : AdjoinRoot (oldD D0)→+*AdjoinRoot D0 :=
  AdjoinRoot.lift (AdjoinRoot.of D0) (oldCoordinate D0) (oldD_root_vanish D0)
theorem scaleMap_Z (D0 Z0 : L[X]) :
    scaleMap D0 (AdjoinRoot.mk (oldD D0) (oldZ Z0))=oldW D0 Z0 := by
  unfold scaleMap oldZ oldW
  rw [AdjoinRoot.lift_mk,eval₂_mul,eval₂_C,eval_at_old_coordinate,mul_comm]

noncomputable def trueMasterValue (D0 Z0 : L[X]) (hm : (oldD D0).Monic)
    (ab : ι→ℕ×ℕ) (r : Fin (oldD D0).natDegree) (j : ι) : L :=
  (AdjoinRoot.modByMonicHom hm (oldValue (AdjoinRoot.root (oldD D0))
     (AdjoinRoot.mk (oldD D0) (oldZ Z0)) (ab j).1 (ab j).2)).coeff r.val
noncomputable def trueMasterTangent (D0 Z0 : L[X]) (hm : (oldD D0).Monic)
    (ab : ι→ℕ×ℕ) (r : Fin (oldD D0).natDegree) (j : ι) : L :=
  (AdjoinRoot.modByMonicHom hm (oldTang (AdjoinRoot.root (oldD D0))
     (AdjoinRoot.mk (oldD D0) (oldZ Z0)) (ab j).1 (ab j).2)).coeff r.val
theorem true_master_rows_give_zeros (D0 Z0 : L[X]) (hm : (oldD D0).Monic)
    (ab : ι→ℕ×ℕ) (c : ι→L)
    (hV : ∀r,∑j, (c j*((2:L)^(ab j).1*32^(ab j).2)) * trueMasterValue D0 Z0 hm ab r j=0)
    (hT : ∀r,∑j, (c j*((2:L)^(ab j).1*32^(ab j).2)) * trueMasterTangent D0 Z0 hm ab r j=0) :
    (∑j,oldWeight D0 ab c j*oldValue (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2=0) ∧
    (∑j,oldWeight D0 ab c j*oldTang (oldCoordinate D0) (oldW D0 Z0) (ab j).1 (ab j).2=0) := by
  let σ := scaleMap D0
  have hx : σ (AdjoinRoot.root (oldD D0))=oldCoordinate D0 := AdjoinRoot.lift_root _
  have hz : σ (AdjoinRoot.mk (oldD D0) (oldZ Z0))=oldW D0 Z0 := scaleMap_Z D0 Z0
  have hc (j : ι) : σ (oldWeight (oldD D0) ab c j)=oldWeight D0 ab c j := by
    rw [oldWeight_exact,oldWeight_exact]
    exact AdjoinRoot.lift_of _
  have hk (g : ι→AdjoinRoot (oldD D0))
      (h : ∀r:Fin (oldD D0).natDegree,
         ∑j,(c j*((2:L)^(ab j).1*32^(ab j).2))*(AdjoinRoot.modByMonicHom hm (g j)).coeff r.val=0) :
      ∑j,oldWeight D0 ab c j*σ (g j)=0 := by
    have H : ∑j,oldWeight (oldD D0) ab c j*g j=0 := by
      apply (AdjoinRoot.powerBasisAux' hm).repr.injective
      ext r
      rw [map_zero,Finsupp.zero_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
      simp_rw [oldWeight_exact, ← show ∀(k:L)(y:AdjoinRoot (oldD D0)),
        k • y = AdjoinRoot.of (oldD D0) k*y from fun k y => Algebra.smul_def k y]
      simp only [map_sum,map_smul,finsetSum_coeff,coeff_smul,smul_eq_mul]
      exact h r
    simpa only [map_sum,map_mul,map_zero,hc] using congrArg σ H
  constructor
  · simpa only [oldValue,map_pow,map_mul,hx,hz] using hk _ hV
  · simpa only [oldTang,map_pow,map_mul,map_add,map_ofNat,map_natCast,hx,hz] using hk _ hT
#print axioms GammaActualQuarticChartFixed.true_master_rows_give_zeros

theorem actual_quartic_master_flags (u : L) (hu : u^3=2) (r : Bool)
    (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀i,(ab i).2≤2)
    (hm : (oldD (if r then reflectX (D (C u)) else D (C u))).Monic)
    (hV : let Dt := if r then reflectX (D (C u)) else D (C u)
          let Zt := if r then reflectX (Z (C u)) else Z (C u)
          ∀i,∑j,(c j*((2:L)^(ab j).1*32^(ab j).2))*trueMasterValue Dt Zt hm ab i j=0)
    (hT : let Dt := if r then reflectX (D (C u)) else D (C u)
          let Zt := if r then reflectX (Z (C u)) else Z (C u)
          ∀i,∑j,(c j*((2:L)^(ab j).1*32^(ab j).2))*trueMasterTangent Dt Zt hm ab i j=0) :
    (if r then reflectX (D (C u)) else D (C u))^2 ∣
       norm3 P (pack ab c 0) (pack ab c 1) (pack ab c 2) := by
  let Dt := if r then reflectX (D (C u)) else D (C u)
  let Zt := if r then reflectX (Z (C u)) else Z (C u)
  obtain ⟨hV',hT'⟩ := true_master_rows_give_zeros Dt Zt hm ab c hV hT
  exact fixed_quartic_local u hu r ab c hb hV' hT'
#print axioms GammaActualQuarticChartFixed.actual_quartic_master_flags
end GammaActualQuarticChartFixed
