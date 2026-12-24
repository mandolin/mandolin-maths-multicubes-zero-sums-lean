import D6ActualExtraRelations
import Mathlib.Algebra.Polynomial.Homogenize
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {A K : Type*} [CommRing A] [CommRing K]
noncomputable def physicalEv (φ : A →+* K) (k c : K) (d : Nat) (p : A[X]) : K :=
  (MvPolynomial.eval₂Hom φ ![k,c]) (p.homogenize d)
theorem physicalEv_mul (φ : A →+* K) (k c : K) {a b : Nat}
    (p q : A[X]) (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    physicalEv φ k c (a+b) (p*q)=physicalEv φ k c a p*physicalEv φ k c b q := by
  unfold physicalEv
  rw [Polynomial.homogenize_mul p q hp hq,map_mul]
theorem physicalEv_sub (φ : A →+* K) (k c : K) (d : Nat) (p q : A[X]) :
    physicalEv φ k c d (p-q)=physicalEv φ k c d p-physicalEv φ k c d q := by
  unfold physicalEv
  rw [Polynomial.homogenize_sub,map_sub]
theorem physicalEv_extra (φ : A →+* K) (k c : K) (w v v2 v3 u e1 e2 : A[X])
    (hw : w.natDegree ≤ 80) (hv : v.natDegree ≤ 80)
    (hv2 : v2.natDegree ≤ 80) (hv3 : v3.natDegree ≤ 80)
    (hu : u.natDegree ≤ 81) (he1 : e1.natDegree ≤ 79) (he2 : e2.natDegree ≤ 79)
    (h1 : v*v-w*v2=u*e1) (h2 : v*v2-w*v3=u*e2) :
    physicalEv φ k c 80 v * physicalEv φ k c 80 v - physicalEv φ k c 80 w * physicalEv φ k c 80 v2
      = physicalEv φ k c 81 u * physicalEv φ k c 79 e1 ∧
    physicalEv φ k c 80 v * physicalEv φ k c 80 v2 - physicalEv φ k c 80 w * physicalEv φ k c 80 v3
      = physicalEv φ k c 81 u * physicalEv φ k c 79 e2 := by
  constructor
  · rw [←physicalEv_mul φ k c v v hv hv,←physicalEv_mul φ k c w v2 hw hv2,
      ←physicalEv_sub φ k c (80+80),h1,physicalEv_mul φ k c u e1 hu he1]
  · rw [←physicalEv_mul φ k c v v2 hv hv2,←physicalEv_mul φ k c w v3 hw hv3,
      ←physicalEv_sub φ k c (80+80),h2,physicalEv_mul φ k c u e2 hu he2]
#print axioms physicalEv_extra
end D6ActualJbase

