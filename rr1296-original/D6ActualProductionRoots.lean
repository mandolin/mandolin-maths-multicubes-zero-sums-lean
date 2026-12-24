import D6ActualCubicShift
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137
variable {K : Type*} [Field K] [CharZero K] [Infinite K]
theorem split_production_roots (R : K) (f : Fact K) (hs : (cubicForFact R f).Splits)
    (hp : (cubicForFact R f).Separable) :
    ∃ t : Fin 3→K, Function.Injective t ∧
       f.c=t 0+t 1+t 2 ∧ R*f.B=t 0*t 1+t 0*t 2+t 1*t 2 ∧ R*f.a=t 0*t 1*t 2 := by
  classical
  let p := cubicForFact R f
  have hd : p.roots.card=3 := hs.natDegree_eq_card_roots.symm.trans (cubicForFact_degree R f)
  have hn : p.roots.Nodup := Polynomial.nodup_roots hp
  obtain ⟨l,hl⟩ := Quotient.exists_rep p.roots
  change (l : Multiset K)=p.roots at hl
  have hm : l.length=3 := by simpa only [←hl,Multiset.coe_card] using hd
  cases l with
  | nil => simp at hm
  | cons a l =>
    cases l with
    | nil => simp at hm
    | cons b l =>
      cases l with
      | nil => simp at hm
      | cons c l =>
        have he : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hm; omega)
        subst l
        have hh : p=(X-C a)*(X-C b)*(X-C c) := by
          have he := hs.eq_prod_roots_of_monic (cubicForFact_monic R f)
          change p=_ at he
          rw [←hl] at he
          simpa [mul_assoc] using he
        have distinct : a≠b ∧ a≠c ∧ b≠c := by simpa [←hl,and_assoc] using hn
        have hh' : p=(X^3-C (a+b+c)*X^2+C (a*b+a*c+b*c)*X-C (a*b*c)) := by
          rw [hh]
          simp only [map_add,map_mul]
          ring
        have atn (n : Nat) := congrArg (fun q : K[X]=>q.coeff n) hh'
        refine ⟨![a,b,c], ?_, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [Ne.symm distinct.1,Ne.symm distinct.2.1,Ne.symm distinct.2.2]
        · have he := atn 2
          simp only [p,cubicForFact,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
          norm_num at he
          change f.c = a+b+c
          linear_combination -he
        · have he := atn 1
          simp only [p,cubicForFact,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
          norm_num at he
          simpa using he
        · have he := atn 0
          simp only [p,cubicForFact,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
          norm_num at he
          simpa using he
#print axioms split_production_roots
end D6ActualJbase




