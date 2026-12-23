import D5CubicNormMatrix
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Basic

namespace D5LocalNormGroups
variable {A B:Type*}[CommGroup A][CommGroup B][Fintype A][Fintype B]

/-- The odd-cubic base-change norm quotient isomorphism.
    A,B are the quadratic norm quotients; their cardinalities
    are the explicit local reciprocity premise. -/
theorem cubic_restriction_norm_bijective
    (res:A→*B)(N:B→*A)(hA:Fintype.card A=2)(hB:Fintype.card B=2)
    (hcomp:∀ a,N (res a)=a^3) :
    Function.Bijective N := by
  apply (Fintype.bijective_iff_surjective_and_card N).2
  refine ⟨?_,hB.trans hA.symm⟩
  intro a
  refine ⟨res a,?_⟩
  rw [hcomp]
  have h:a^2=1:=by
    have h0 : a^Fintype.card A=1 := pow_card_eq_one
    simpa [hA] using h0
  rw [show (3:ℕ)=2+1 by decide,pow_add,h,pow_one,one_mul]

theorem cubic_local_norm_recovers_class
    (res:A→*B)(N:B→*A)(hA:Fintype.card A=2)(hB:Fintype.card B=2)
    (hcomp:∀ a,N (res a)=a^3)(b:B)(hb:N b=1): b=1 :=by
  apply (cubic_restriction_norm_bijective res N hA hB hcomp).1
  rwa [map_one]

/-- If all other degree factors of a cubic contribute quadratic norms,
    and the total norm is a quadratic norm, the one degree-one
    remaining component must itself be a norm. -/
theorem remaining_degree_one {G:Type*}[CommGroup G](Norms:Subgroup G)
    (a b c:G)(ha:a∈Norms)(hb:b∈Norms)(hTotal:a*b*c∈Norms):c∈Norms:=by
  have H: (a*b)⁻¹*(a*b*c)∈Norms:=
    Norms.mul_mem (Norms.inv_mem (Norms.mul_mem ha hb)) hTotal
  rw [←mul_assoc,inv_mul_cancel,one_mul] at H
  exact H

/-- More general one exceptional degree-one component, product over
    a finite list; avoids assuming each independently chosen target. -/
theorem remaining_degree_one_list {G:Type*}[CommGroup G](Norms:Subgroup G)
    (xs:List G)(c:G)(h:∀ x∈xs,x∈Norms)(ht:xs.prod*c∈Norms):c∈Norms:=by
  have hp:xs.prod∈Norms:=by
    clear ht
    induction xs with
    | nil=>simp
    | cons a as ih =>
      rw [List.prod_cons]
      exact Norms.mul_mem (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])))
  have H:=Norms.mul_mem (Norms.inv_mem hp) ht
  rw [←mul_assoc,inv_mul_cancel,one_mul] at H
  exact H

#print axioms cubic_restriction_norm_bijective
#print axioms cubic_local_norm_recovers_class
#print axioms remaining_degree_one
#print axioms remaining_degree_one_list
end D5LocalNormGroups
