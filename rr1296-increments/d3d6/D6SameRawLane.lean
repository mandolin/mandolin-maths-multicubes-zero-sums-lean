import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.Div

namespace GammaActualKxLane
variable {R : Type*} [CommRing R]
def mon (u i : R) (a : Fin 6) := u^(a.val%3)*i^(a.val/3)
def lowBase (u i : R) (U I : ℕ) :=
 (if U≥3 then 2 else 1)*(if I≥2 then -1 else 1)*u^(U%3)*i^(I%2)
def carry (u i eu ei : R) (U I : ℕ) :=
 u^(U%3)*((if U≥3 then eu*i^I else 0)+(if I≥2 then ei*(if U≥3 then 2 else 1) else 0))
theorem actual_kx_monomial (u i q eu ei : R) (hu : u^3=2+q*eu) (hi : i^2= -1+q*ei) (U I : ℕ)
    (hU : U≤4) (hI : I≤2) :
    u^U*i^I=lowBase u i U I+q*carry u i eu ei U I := by
  unfold lowBase carry
  have h1 : u^U=u^(U%3)*((if U≥3 then 2 else 1)+q*(if U≥3 then eu else 0)) := by
    by_cases hh : 3≤U
    · have eq : U%3+3=U := by omega
      nth_rewrite 1 [←eq]
      rw [pow_add,hu]
      simp [hh]
    · have eq : U%3=U := Nat.mod_eq_of_lt (by omega)
      simp [hh,eq]
  have h2 : i^I=(if I≥2 then -1 else 1)*i^(I%2)+q*(if I≥2 then ei else 0) := by
    by_cases hh : 2≤I
    · have eq : I=2 := by omega
      subst I
      simpa using hi
    · have eq : I%2=I := Nat.mod_eq_of_lt (by omega)
      simp [hh,eq]
  calc
    u^U*i^I= u^(U%3)*((if U≥3 then 2 else 1)+q*(if U≥3 then eu else 0))*i^I := by rw [←h1]
    _=_ := by
      by_cases hU' : 3≤U <;> by_cases hI' : 2≤I <;>
        simp only [hU',hI',if_true,if_false, mul_zero, add_zero] at h2 ⊢
      · linear_combination (2*u^(U%3))*h2
      · linear_combination (2*u^(U%3))*h2
      · linear_combination (u^(U%3))*h2
      · linear_combination (u^(U%3))*h2

theorem actual_kx_basis_multiplication (u i q eu ei : R)
    (hu : u^3=2+q*eu) (hi : i^2= -1+q*ei) (a b : Fin 6) :
    let U := a.val%3+b.val%3
    let I := a.val/3+b.val/3
    mon u i a * mon u i b=lowBase u i U I+q*carry u i eu ei U I := by
  have hA:=a.isLt
  have hB:=b.isLt
  dsimp only
  unfold mon
  rw [show u^(a.val%3)*i^(a.val/3)*(u^(b.val%3)*i^(b.val/3))=
     u^(a.val%3+b.val%3)*i^(a.val/3+b.val/3) by rw [pow_add,pow_add];ring]
  exact actual_kx_monomial u i q eu ei hu hi _ _ (by omega) (by omega)

def value (u i : R) (c : Fin 6→R) := ∑a,c a*mon u i a
def lowProduct (u i : R) (a b : Fin 6→R) :=
   ∑j,∑k,a j*b k*lowBase u i (j.val%3+k.val%3) (j.val/3+k.val/3)
def carryProduct (u i eu ei : R) (a b : Fin 6→R) :=
   ∑j,∑k,a j*b k*carry u i eu ei (j.val%3+k.val%3) (j.val/3+k.val/3)
theorem actual_kx_product (u i q eu ei : R)
    (hu : u^3=2+q*eu) (hi : i^2= -1+q*ei) (a b : Fin 6→R) (ea eb : R) :
    (value u i a+q*ea)*(value u i b+q*eb)=
    lowProduct u i a b + q*(carryProduct u i eu ei a b+ea*value u i b+eb*value u i a+q*ea*eb) := by
  have H : value u i a*value u i b=lowProduct u i a b+q*carryProduct u i eu ei a b := by
    unfold value lowProduct carryProduct
    rw [Finset.sum_mul, Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have h := actual_kx_basis_multiplication u i q eu ei hu hi j k
    dsimp only at h
    linear_combination (a j*b k)*h
  linear_combination H

#print axioms GammaActualKxLane.actual_kx_basis_multiplication
#print axioms GammaActualKxLane.actual_kx_product

def rawIndex (a b : Fin 6) : Fin 6 :=
  ⟨(a.val%3+b.val%3)%3 + 3*((a.val/3+b.val/3)%2), by omega⟩
def rawFactor (a b : Fin 6) : R :=
  (if a.val%3+b.val%3≥3 then 2 else 1)*(if a.val/3+b.val/3≥2 then -1 else 1)
def rawMul (a b : Fin 6→R) (k : Fin 6) :=
  ∑i,∑j, if rawIndex i j=k then a i*b j*rawFactor i j else 0
theorem actual_rawIndex_eval (u i : R) (a b : Fin 6) :
    rawFactor (R:=R) a b*mon u i (rawIndex a b)=
    lowBase u i (a.val%3+b.val%3) (a.val/3+b.val/3) := by
  unfold rawFactor mon lowBase
  have h1 : (rawIndex a b).val%3=(a.val%3+b.val%3)%3 := by unfold rawIndex;dsimp only;omega
  have h2 : (rawIndex a b).val/3=(a.val/3+b.val/3)%2 := by unfold rawIndex;dsimp only;omega
  rw [h1,h2]
  ring
theorem actual_raw_product_eval (u i : R) (a b : Fin 6→R) :
    value u i (rawMul a b)=lowProduct u i a b := by
  unfold value rawMul lowProduct
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [mul_assoc,actual_rawIndex_eval]
theorem actual_raw_low_embedding (u i : R) (hU : u^3=2) (hI : i^2= -1) (a b : Fin 6→R) :
    value u i (rawMul a b)=value u i a*value u i b := by
  rw [actual_raw_product_eval]
  simpa only [zero_mul,add_zero] using
     (actual_kx_product u i 0 0 0 (by simp [hU]) (by simp [hI]) a b 0 0).symm

structure Pair (R : Type*) [CommRing R] where
  c : Fin 6→R
  e : R
def Pair.ev (p : Pair R) (u i q : R) := value u i p.c+q*p.e
def plus (x y : Pair R) : Pair R := ⟨fun k=>x.c k+y.c k,x.e+y.e⟩
def neg (x : Pair R) : Pair R := ⟨fun k=> -(x.c k),-x.e⟩
def times (u i q eu ei : R) (x y : Pair R) : Pair R :=
  ⟨rawMul x.c y.c,
    x.e*(value u i y.c+q*y.e)+value u i x.c*y.e+carryProduct u i eu ei x.c y.c⟩
theorem value_add (u i : R) (a b : Fin 6→R) :
    value u i (fun k=>a k+b k)=value u i a+value u i b := by
  simp only [value,add_mul,Finset.sum_add_distrib]
theorem value_neg (u i : R) (a : Fin 6→R) :
    value u i (fun k=> -(a k))= -(value u i a) := by
  simp only [value,neg_mul,Finset.sum_neg_distrib]
theorem actual_times_pair (u i q eu ei : R) (hu : u^3=2+q*eu) (hi : i^2= -1+q*ei) (x y : Pair R) :
    (times u i q eu ei x y).ev u i q=x.ev u i q*y.ev u i q := by
  simp only [Pair.ev,times,actual_raw_product_eval]
  rw [actual_kx_product u i q eu ei hu hi]
  ring

inductive Expr (R : Type*) [CommRing R]
  | lit : Pair R → Expr R
  | plus : Expr R → Expr R → Expr R
  | neg : Expr R → Expr R
  | times : Expr R → Expr R → Expr R
def Expr.replay (u i q eu ei : R) : Expr R → Pair R
  | .lit p => p
  | .plus x y => GammaActualKxLane.plus (x.replay u i q eu ei) (y.replay u i q eu ei)
  | .neg x => GammaActualKxLane.neg (x.replay u i q eu ei)
  | .times x y => GammaActualKxLane.times u i q eu ei (x.replay u i q eu ei) (y.replay u i q eu ei)
def Expr.eval (lit : Pair R→R) : Expr R → R
  | .lit p => lit p
  | .plus x y => x.eval lit+y.eval lit
  | .neg x => -(x.eval lit)
  | .times x y => x.eval lit*y.eval lit
theorem actual_all_replayed_low (u0 i0 q eu ei u i : R) (hU : u^3=2) (hI : i^2= -1) (p : Expr R) :
    value u i (p.replay u0 i0 q eu ei).c=p.eval (fun l=>value u i l.c) := by
  induction p with
  | lit => rfl
  | plus x y hx hy => simp only [Expr.replay,Expr.eval,plus,value_add,hx,hy]
  | neg x hx => simp only [Expr.replay,Expr.eval,neg,value_neg,hx]
  | times x y hx hy => simp only [Expr.replay,Expr.eval,times,actual_raw_low_embedding u i hU hI,hx,hy]
theorem actual_all_replayed_at_q (u i q eu ei : R) (hU : u^3=2+q*eu) (hI : i^2= -1+q*ei) (p : Expr R) :
    (p.replay u i q eu ei).ev u i q=p.eval (fun l=>l.ev u i q) := by
  induction p with
  | lit => rfl
  | plus x y hx hy =>
    simp only [Expr.replay,Expr.eval,plus,Pair.ev,value_add] at hx hy ⊢
    linear_combination hx+hy
  | neg x hx =>
    simp only [Expr.replay,Expr.eval,neg,Pair.ev,value_neg] at hx ⊢
    linear_combination -hx
  | times x y hx hy => simp only [Expr.replay,Expr.eval,actual_times_pair u i q eu ei hU hI,hx,hy]
#print axioms GammaActualKxLane.actual_all_replayed_low
#print axioms GammaActualKxLane.actual_all_replayed_at_q
end GammaActualKxLane


namespace GammaActualKxLowSeparation
variable {L : Type*} [Field L] [CharZero L]
def realHalf (c : Fin 6→L) (x : L) := c 0+c 1*x+c 2*x^2
def imagHalf (c : Fin 6→L) (x : L) := c 3+c 4*x+c 5*x^2
def sixVal (c : Fin 6→L) (u i : L) := realHalf c u+i*imagHalf c u
theorem omega_poly (w : L) (h : w^3=1) (h1 : w≠1) : 1+w+w^2=0 := by
  have hh : (w-1)*(1+w+w^2)=0 := by linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h1)
theorem triple_vanishing (u w a b c : L) (hu : u≠0) (hw : w^3=1) (hw1 : w≠1)
    (h0 : a+b*u+c*u^2=0)
    (h1 : a+b*(u*w)+c*(u*w)^2=0)
    (h2 : a+b*(u*w^2)+c*(u*w^2)^2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have E := omega_poly w hw hw1
  have ha : 3*a=0 := by
    linear_combination h0+h1+h2-(b*u+c*u^2)*E-c*u^2*w*hw
  have hb : 3*u*b=0 := by
    linear_combination h0+w^2*h1+w*h2-(a+c*u^2)*E-(2*b*u+c*u^2*(w+w^2))*hw
  have hc : 3*u^2*c=0 := by
    linear_combination h0+w*h1+w^2*h2-(a+b*u)*E-(b*u*w+c*u^2*(w^3+2))*hw
  have h3 : (3:L)≠0 := by norm_num
  exact ⟨(mul_eq_zero.mp ha).resolve_left h3,(mul_eq_zero.mp hb).resolve_left (mul_ne_zero h3 hu),
     (mul_eq_zero.mp hc).resolve_left (mul_ne_zero h3 (pow_ne_zero _ hu))⟩

theorem exact_split_phase (c : Fin 6→L) (u i : L) (hi : i≠0)
    (hpos : sixVal c u i=0) (hneg : sixVal c u (-i)=0) :
    realHalf c u=0 ∧ imagHalf c u=0 := by
  unfold sixVal at hpos hneg
  have H₀ : 2 * realHalf c u=0 := by linear_combination hpos + hneg
  have H₁ : (2*i) * imagHalf c u=0 := by linear_combination hpos-hneg
  have h2 : (2:L)≠0 := by norm_num
  exact ⟨(mul_eq_zero.mp H₀).resolve_left h2,(mul_eq_zero.mp H₁).resolve_left (mul_ne_zero h2 hi)⟩

theorem actual_zero_low_six_from_all_conjugates (c : Fin 6→L) (u i w : L)
    (hu : u^3=2) (hi : i^2= -1) (hW : w^3=1) (hw : w≠1)
    (h0 : sixVal c u i=0) (h0' : sixVal c u (-i)=0)
    (h1 : sixVal c (u*w) i=0) (h1' : sixVal c (u*w) (-i)=0)
    (h2 : sixVal c (u*w^2) i=0) (h2' : sixVal c (u*w^2) (-i)=0) :
    ∀k,c k=0 := by
  have hi' : i≠0 := by intro e;rw [e] at hi;norm_num at hi
  have hu' : u≠0 := by intro e;rw [e] at hu;norm_num at hu
  have H0 := exact_split_phase c u i hi' h0 h0'
  have H1 := exact_split_phase c (u*w) i hi' h1 h1'
  have H2 := exact_split_phase c (u*w^2) i hi' h2 h2'
  obtain ⟨c0,c1,c2⟩ := triple_vanishing u w (c 0) (c 1) (c 2) hu' hW hw H0.1 H1.1 H2.1
  obtain ⟨c3,c4,c5⟩ := triple_vanishing u w (c 3) (c 4) (c 5) hu' hW hw H0.2 H1.2 H2.2
  intro k
  fin_cases k <;> assumption
#print axioms GammaActualKxLowSeparation.actual_zero_low_six_from_all_conjugates

def lane (c : Fin 6→L) (err q u i : L) :=
    sixVal c u i+q*err
theorem exact_q_lane_pull (c : Fin 6→L) (err q u0 i0 u i w : L)
    (hu : u^3=2) (hi : i^2= -1) (hW : w^3=1) (hw : w≠1)
    (h0 : sixVal c u i=0) (h0' : sixVal c u (-i)=0)
    (h1 : sixVal c (u*w) i=0) (h1' : sixVal c (u*w) (-i)=0)
    (h2 : sixVal c (u*w^2) i=0) (h2' : sixVal c (u*w^2) (-i)=0) :
    lane c err q u0 i0=q*err := by
  have hh := actual_zero_low_six_from_all_conjugates c u i w hu hi hW hw h0 h0' h1 h1' h2 h2'
  simp [lane,sixVal,realHalf,imagHalf,hh]

open Polynomial in
theorem exact_polynomial_lane_pull (R E : L[X]) (c : ℕ→Fin 6→L) (q u0 i0 u i w : L)
    (hu : u^3=2) (hi : i^2= -1) (hW : w^3=1) (hw : w≠1)
    (h0 : ∀k,sixVal (c k) u i=0) (h0' : ∀k,sixVal (c k) u (-i)=0)
    (h1 : ∀k,sixVal (c k) (u*w) i=0) (h1' : ∀k,sixVal (c k) (u*w) (-i)=0)
    (h2 : ∀k,sixVal (c k) (u*w^2) i=0) (h2' : ∀k,sixVal (c k) (u*w^2) (-i)=0)
    (hEval : ∀k,R.coeff k=lane (c k) (E.coeff k) q u0 i0) :
    R=C q*E := by
  ext k
  rw [coeff_C_mul,hEval]
  exact exact_q_lane_pull _ _ _ _ _ _ _ _ hu hi hW hw (h0 k) (h0' k) (h1 k) (h1' k) (h2 k) (h2' k)
#print axioms GammaActualKxLowSeparation.exact_polynomial_lane_pull
end GammaActualKxLowSeparation

namespace GammaActualKxUnified
open GammaActualKxLane GammaActualKxLowSeparation
variable {L : Type*} [Field L] [CharZero L]
theorem value_is_actual_six (a : Fin 6→L) (u i : L) : value u i a=sixVal a u i := by
  unfold value mon sixVal realHalf imagHalf
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  norm_num
  rw [show (2:Fin 5).succ=(3:Fin 6) from rfl,
    show (2:Fin 4).succ.succ=(4:Fin 6) from rfl,
    show (2:Fin 3).succ.succ.succ=(5:Fin 6) from rfl]
  ring

theorem actual_same_expression_q_pull (p : Expr L) (q u0 i0 eu ei u i w : L)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hW : w^3=1) (hw : w≠1)
    (h0 : p.eval (fun x=>value u i x.c)=0)
    (h0' : p.eval (fun x=>value u (-i) x.c)=0)
    (h1 : p.eval (fun x=>value (u*w) i x.c)=0)
    (h1' : p.eval (fun x=>value (u*w) (-i) x.c)=0)
    (h2 : p.eval (fun x=>value (u*w^2) i x.c)=0)
    (h2' : p.eval (fun x=>value (u*w^2) (-i) x.c)=0) :
    p.eval (fun x=>x.ev u0 i0 q)=q*(p.replay u0 i0 q eu ei).e := by
  let a := p.replay u0 i0 q eu ei
  have hi' : (-i)^2= -1 := by simpa using hi
  have hu1 : (u*w)^3=2 := by rw [mul_pow,hu,hW,mul_one]
  have hw6 : w^6=1 := by rw [show w^6=(w^3)^2 by ring,hW,one_pow]
  have hu2 : (u*w^2)^3=2 := by rw [mul_pow,hu,←pow_mul];norm_num [hw6]
  have hh (x y : L) (hx : x^3=2) (hy : y^2= -1) (h : p.eval (fun p=>value x y p.c)=0) :
      sixVal a.c x y=0 := by
    rw [←value_is_actual_six]
    exact (actual_all_replayed_low u0 i0 q eu ei x y hx hy p).trans h
  have hcz := actual_zero_low_six_from_all_conjugates a.c u i w hu hi hW hw
    (hh u i hu hi h0) (hh u (-i) hu hi' h0') (hh (u*w) i hu1 hi h1)
    (hh (u*w) (-i) hu1 hi' h1') (hh (u*w^2) i hu2 hi h2) (hh (u*w^2) (-i) hu2 hi' h2')
  rw [←actual_all_replayed_at_q u0 i0 q eu ei hU0 hI0]
  change a.ev u0 i0 q=q*a.e
  simp [Pair.ev,value,hcz]

#print axioms GammaActualKxUnified.actual_same_expression_q_pull
end GammaActualKxUnified
