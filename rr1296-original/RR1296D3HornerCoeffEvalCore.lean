import Lean
namespace RR1296D3HornerCoeffEvalCore
open Lean.Grind
variable {R S : Type} [CommRing R] [CommRing S]

def sumN (f:Nat→S):Nat→S
 | 0=>0
 | n+1=>sumN f n+f n

def coeff (a:List R)(i:Nat):R:=a.getD i 0

def horner (f:R→S)(s:S):List R→S
 | []=>0
 | a::t=>f a+s*horner f s t

theorem head_sum (f:Nat→S)(n:Nat):
    sumN f (n+1)=f 0+sumN (fun i=>f (i+1)) n:=by
  induction n with
  | zero=>simp [sumN];grind
  | succ n ih=>rw [sumN,ih,sumN];grind

theorem sumN_congr (f g:Nat→S)(n:Nat)
    (H:∀i,i<n→f i=g i):sumN f n=sumN g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumN,sumN,H n (by omega),ih (fun i hi=>H i (by omega))]

theorem sumN_mul_left (s:S)(f:Nat→S)(n:Nat):
    sumN (fun i=>s*f i) n=s*sumN f n:=by
  induction n with
  | zero=>simp [sumN];grind
  | succ n ih=>rw [sumN,ih,sumN];grind

theorem coeff_cons_zero (a:R)(t:List R):coeff (a::t) 0=a:=rfl
theorem coeff_cons_succ (a:R)(t:List R)(i:Nat):
    coeff (a::t) (i+1)=coeff t i:=rfl

/-- Interprets the coefficients in a different ring; no injectivity,
    field, character, or pointwise polynomial identity assumption. -/
theorem horner_as_coeff (f:R→S)(s:S)(l:List R):
    horner f s l=sumN (fun i=>f (coeff l i)*s^i) l.length:=by
  induction l with
  | nil=>rfl
  | cons a t ih=>
    rw [horner,List.length_cons,head_sum,coeff_cons_zero,ih,Semiring.pow_zero]
    have H:(fun i=>f (coeff (a::t) (i+1))*s^(i+1))=
        (fun i=>s*(f (coeff t i)*s^i)):=by
      funext i
      rw [coeff_cons_succ,Semiring.pow_succ]
      grind
    rw [H,sumN_mul_left]
    grind

theorem map_horner (f:R→S)(s:S)(l:List R):
    horner f s l=horner (fun y:S=>y) s (l.map f):=by
  induction l with
  | nil=>rfl
  | cons a t ih=>rw [List.map_cons,horner,horner,ih]

/-- One evaluation formula works when target is any polynomial quotient,
    the polynomial ring itself, or another coefficient ring. -/
theorem horner_append (f:R→S)(s:S)(a b:List R):
    horner f s (a++b)=horner f s a+s^a.length*horner f s b:=by
  induction a with
  | nil=>simp [horner,Semiring.pow_zero];grind
  | cons a t ih=>
    rw [List.cons_append,horner,ih,horner,List.length_cons,Semiring.pow_succ]
    grind

theorem horner_monic (f:R→S)(s:S)(d:List R):
    s^d.length+horner f s d=sumN (fun i=>f (coeff d i)*s^i) d.length+s^d.length:=by
  rw [horner_as_coeff]
  grind

#print axioms head_sum
#print axioms sumN_congr
#print axioms sumN_mul_left
#print axioms coeff_cons_zero
#print axioms coeff_cons_succ
#print axioms horner_as_coeff
#print axioms map_horner
#print axioms horner_append
#print axioms horner_monic
end RR1296D3HornerCoeffEvalCore
