import RR1296D3FullIndependentSupport
namespace RR1296D3PolynomialSupportGuards
open Multicubes Polynomial RR1296D3Bridge RR1296D3ActiveCurvePoints RR1296D3ActiveSupportConditions RR1296D3FixedSupportAvoidance
variable {K : Type*} [Field K] [CharZero K]
def supportGuard (y : Fin 4 → K) : Fin 6 → K := ![
  y 0*y 1-1,
  y 0^2-2*y 2*y 0+1,
  (2+y 3)*y 0^2+(2-y 3),
  1-2*y 2*y 1+y 1^2,
  (2+y 3)+(2-y 3)*y 1^2,
  (-2*y 3)^2+4*(2-y 3)*(2+y 3)*y 2^2]
def branchGuard (y : Fin 4 → K) : Fin 4 → K := ![y 0^2+1,y 1^2+1,y 2,y 3]
theorem supportGuard_conditions (y : Fin 4 → K) (hp : 2+y 3≠0) (H : ∀ j, supportGuard y j ≠0) : supportConditions y := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact fun e => H 0 (by simp [supportGuard,e])
  · exact H 1
  · intro e
    unfold delta at e
    field_simp [hp] at e
    apply H 2
    simp [supportGuard]
    linear_combination e
  · exact H 3
  · intro e
    unfold delta at e
    field_simp [hp] at e
    apply H 4
    simp [supportGuard]
    linear_combination e
  · intro e
    unfold delta at e
    field_simp [hp] at e
    apply H 5
    simp [supportGuard]
    linear_combination e
theorem branchGuard_conditions (y : Fin 4 → K) (H : ∀ j, branchGuard y j ≠0) : branchAvoid y :=
  ⟨H 0,H 1,H 2,H 3⟩
theorem independent_support_guards_nonzero : (∀ j, supportGuard (RR1296D3FullIndependentSupport.yWitness (K:=K)) j≠0) ∧
    (∀ j, branchGuard (RR1296D3FullIndependentSupport.yWitness (K:=K)) j≠0) := by
  have h0 : RR1296D3FullIndependentSupport.yWitness (K:=K) 0=2 := rfl
  have h1 : RR1296D3FullIndependentSupport.yWitness (K:=K) 1=3 := rfl
  have h2 : RR1296D3FullIndependentSupport.yWitness (K:=K) 2=4 := rfl
  have h3 : RR1296D3FullIndependentSupport.yWitness (K:=K) 3=5 := rfl
  constructor <;> intro j <;> fin_cases j <;> simp [supportGuard,branchGuard,h0,h1,h2,h3] <;> norm_num
#print axioms supportGuard_conditions
#print axioms branchGuard_conditions
#print axioms independent_support_guards_nonzero
end RR1296D3PolynomialSupportGuards


