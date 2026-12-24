import D6ActualSpectrumMomBind
import D6ActualExtraMoments
set_option linter.all false
namespace D6ActualJbase
variable {S : Type*} [CommRing S]
abbrev JointRoots := Fin 4 → Fin 3
def jointWeight (w : Fin 4 → Fin 3 → S) (a : JointRoots) : S := ∏ i, w i (a i)
def jointRho (t : Fin 4 → Fin 3 → S) (a : JointRoots) : S := -(∏ i, t i (a i))
def shiftedWeight (w t : Fin 4 → Fin 3 → S) (sh : Fin 4 → Nat) (i : Fin 4) (j : Fin 3) : S :=
  w i j * t i j ^ sh i
theorem physical_joint_shifted_moment (w t : Fin 4 → Fin 3 → S) (sh : Fin 4 → Nat) (n : Nat) :
    (∑ a : JointRoots, jointWeight (shiftedWeight w t sh) a * jointRho t a ^ n)
    = (-1:S)^n * ∏ i : Fin 4, ∑ j : Fin 3, w i j * t i j ^ (n + sh i) := by
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold jointWeight jointRho shiftedWeight
  rw [neg_eq_neg_one_mul,mul_pow,← Finset.prod_pow]
  calc
    _ = (-1:S)^n * ((∏ i : Fin 4, w i (a i)*t i (a i)^sh i)*(∏ i : Fin 4,t i (a i)^n)) := by ring
    _ = _ := by
      rw [←Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [pow_add]
      ring
#print axioms physical_joint_shifted_moment
end D6ActualJbase


