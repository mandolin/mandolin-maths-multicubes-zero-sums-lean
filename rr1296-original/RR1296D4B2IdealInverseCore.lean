import RR1296D4B2ActualTargetModulo
import Mathlib.RingTheory.Ideal.Operations
namespace RR1296D4B2IdealInverseCore
variable {R : Type*} [CommRing R]
theorem complementary_ideal_product (n x q c u v w : R) (hxq : x*q=n*c) (h : u*n+v*x+w*q=1) :
    Ideal.span ({n,x}:Set R)*Ideal.span ({n,q}:Set R)=Ideal.span ({n}:Set R) := by
  let I := Ideal.span ({n,x}:Set R)
  let J := Ideal.span ({n,q}:Set R)
  let N := Ideal.span ({n}:Set R)
  change I*J=N
  apply le_antisymm
  · apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨a1,a2,rfl⟩ := Ideal.mem_span_pair.mp ha
    obtain ⟨b1,b2,rfl⟩ := Ideal.mem_span_pair.mp hb
    apply Ideal.mem_span_singleton.mpr
    refine ⟨a1*b1*n+a1*b2*q+a2*b1*x+a2*b2*c,?_⟩
    linear_combination a2*b2*hxq
  · apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    have hnI : n∈I := Ideal.subset_span (by simp)
    have hxI : x∈I := Ideal.subset_span (by simp)
    have hnJ : n∈J := Ideal.subset_span (by simp)
    have hqJ : q∈J := Ideal.subset_span (by simp)
    have H1 : n*n∈I*J := Ideal.mul_mem_mul hnI hnJ
    have H2 : x*n∈I*J := Ideal.mul_mem_mul hxI hnJ
    have H3 : n*q∈I*J := Ideal.mul_mem_mul hnI hqJ
    have HT := (I*J).add_mem ((I*J).add_mem ((I*J).mul_mem_left u H1) ((I*J).mul_mem_left v H2)) ((I*J).mul_mem_left w H3)
    have EQ : u*(n*n)+v*(x*n)+w*(n*q)=n := by linear_combination n*h
    rw [EQ] at HT
    exact HT
theorem inverse_ideal_from_derivative_Bezout (n x q c q0 r u w : R)
    (hxq : x*q=n*c) (hq : q=q0+x*r) (hbez : u*n+w*q0=1) :
    Ideal.span ({n,x}:Set R)*Ideal.span ({n,q}:Set R)=Ideal.span ({n}:Set R) := by
  apply complementary_ideal_product n x q c u (-w*r) w hxq
  linear_combination w*hq+hbez
#print axioms complementary_ideal_product
#print axioms inverse_ideal_from_derivative_Bezout
end RR1296D4B2IdealInverseCore

