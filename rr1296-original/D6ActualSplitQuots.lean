import D6ActualSplitSource
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
def laneAt (F W T : I→S) (q : Nat) : S := spectralWeighted F (fun a=>W a*T a^q)
theorem laneAt_quotients (F W T : I→S) :
    ∃ q1 q2 : S, laneAt F W T 1*laneAt F W T 1-laneAt F W T 0*laneAt F W T 2=allFactors F*q1 ∧
      laneAt F W T 1*laneAt F W T 2-laneAt F W T 0*laneAt F W T 3=allFactors F*q2 := by
  have h := two_extra_exact F W T
  exact ⟨_,_,by simpa only [laneAt,pow_one,pow_zero,mul_one,pow_two] using h.1,
    by simpa only [laneAt,pow_one,pow_zero,mul_one] using h.2⟩
variable {K : Type*} [Field K] [CharZero K]
theorem all_split_true_quot (t : Fin 4→Fin 3→K) (j : Fin 4) :
    ∃ q1 q2 : K[X], lanePoly t j 1 * lanePoly t j 1 - lanePoly t j 0 * lanePoly t j 2=jointE t*q1 ∧
      lanePoly t j 1*lanePoly t j 2-lanePoly t j 0*lanePoly t j 3=jointE t*q2 :=
  @laneAt_quotients K[X] JointRoots _ _ _
    (fun a=>linearRev (jointRho t a))
    (fun a=>C (jointWeight (fun k=>blockWeight (t k)) a))
    (fun a=>C (t j (a j)))
#print axioms all_split_true_quot
end D6ActualJbase

