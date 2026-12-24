import D5HasseThin
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.LinearCombination
namespace D5HasseCyclicThin
open Polynomial QuadraticAlgebra D5HasseThin
noncomputable section
variable {K:Type*}[Field K][CharZero K]

/-- The actual quadratic star is an algebra automorphism of exactly
the same QuadraticAlgebra, not a substitute abstract extension. -/
def starAut (A:K):QuadraticAlgebra K (-A) 0 ≃ₐ[K] QuadraticAlgebra K (-A) 0 where
  toFun:=star
  invFun:=star
  left_inv:=star_star
  right_inv:=star_star
  map_mul' x y:=by rw [star_mul,mul_comm]
  map_add' x y:=star_add x y
  commutes' r:=by ext <;> simp

theorem starAut_ne_refl (A:K):
    starAut A≠(AlgEquiv.refl : QuadraticAlgebra K (-A) 0 ≃ₐ[K] QuadraticAlgebra K (-A) 0):=by
  intro H
  have E:=congrArg (fun g:QuadraticAlgebra K (-A) 0 ≃ₐ[K] QuadraticAlgebra K (-A) 0 =>
    (g (⟨0,1⟩:QuadraticAlgebra K (-A) 0)).im) H
  change -(1:K)=1 at E
  have HD:(2:K)=0:=by linear_combination -E
  exact two_ne_zero HD

section Cyclic
variable (A:K)[Fact (∀r:K,r^2≠ -A+0*r)]
local notation "L" => QuadraticAlgebra K (-A) 0
/-- Degree two field extension has exactly the distinct identity and
star automorphisms. Upper bound uses the actual finite basis
independence theorem for algebra homomorphisms. -/
theorem card_aut_two:Nat.card (L ≃ₐ[K] L)=2:=by
  let i:(L ≃ₐ[K] L)→(L →ₐ[K] L):=fun f=>f.toAlgHom
  have hi:Function.Injective i:=AlgEquiv.coe_toAlgHom_injective
  letI:Finite (L ≃ₐ[K] L):=Finite.of_injective i hi
  have hup:Nat.card (L ≃ₐ[K] L)≤2:=by
    refine (Nat.card_le_card_of_injective i hi).trans ?_
    have H:=card_algHom_le_finrank K L L
    rw [QuadraticAlgebra.finrank_eq_two (-A) (0:K)] at H
    exact H
  letI:Nontrivial (L ≃ₐ[K] L):=⟨⟨starAut A,AlgEquiv.refl,starAut_ne_refl A⟩⟩
  have hlo:1<Nat.card (L ≃ₐ[K] L):=Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  exact le_antisymm hup (Nat.succ_le_of_lt hlo)

theorem quadratic_isGalois:IsGalois K L:=by
  apply IsGalois.of_card_aut_eq_finrank K L
  rw [card_aut_two A,QuadraticAlgebra.finrank_eq_two (-A) (0:K)]

theorem quadratic_isCyclic:IsCyclic (L ≃ₐ[K] L):=by
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  exact isCyclic_of_prime_card (p:=2) (card_aut_two A)
end Cyclic

theorem actual_nonsplit_fact (d A:ℚ)[Fact (Irreducible (cubicP d))]
    (hNS:¬∃ j:B d,j^2= -ScalarA (cubicP d) A):
    ∀ r:B d,r^2≠ -(AdjoinRoot.of (cubicP d) A)+0*r:=by
  intro r hr
  apply hNS
  exact ⟨r,by simpa [ScalarA] using hr⟩

/-- Actual same Six algebra under the known non-square hypothesis. -/
theorem actual_six_cyclic (d A:ℚ)[Fact (Irreducible (cubicP d))]
    (hNS:¬∃ j:B d,j^2= -ScalarA (cubicP d) A):
    letI:Fact (∀ r:B d,r^2≠ -(AdjoinRoot.of (cubicP d) A)+0*r):=⟨actual_nonsplit_fact d A hNS⟩
    IsGalois (B d) (Six d A) ∧ IsCyclic (Six d A ≃ₐ[B d] Six d A):=by
  letI : Fact (∀ r:B d,r^2≠ -(AdjoinRoot.of (cubicP d) A)+0*r):=⟨actual_nonsplit_fact d A hNS⟩
  exact ⟨quadratic_isGalois (AdjoinRoot.of (cubicP d) A),
    quadratic_isCyclic (AdjoinRoot.of (cubicP d) A)⟩

#print axioms starAut
#print axioms starAut_ne_refl
#print axioms card_aut_two
#print axioms quadratic_isGalois
#print axioms quadratic_isCyclic
#print axioms actual_nonsplit_fact
#print axioms actual_six_cyclic
end
end D5HasseCyclicThin

