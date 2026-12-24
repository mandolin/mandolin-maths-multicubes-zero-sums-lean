import RR1296D3ActualDivisorBlockTable
import RR1296D3PointSumVanish
import RR1296D3FixedSupportAvoidance
import RR1296D3FixedQuarticDisjoint
import RR1296D3FixedWeierDisjoint
namespace RR1296D3ActualSupportExtract
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor RR1296D3PointSumVanish
open RR1296D3ActualSupportMass RR1296D3ActiveCurvePoints RR1296D3ActualWeierstrassGeometry RR1296D3Quartic RR1296D3Bridge
open scoped BigOperators
universe u v
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
theorem pointSum_nonzero_witness {α : Type v} (s : Finset α) (f : ∀ a∈s, actualCurve K) (n : ℤ) (z : actualCurve K)
    (H : pointSum s f n z ≠ 0) : ∃ a : s, f a.val a.property = z := by
  classical
  by_contra h
  apply H
  exact pointSum_outside s f n z (fun a e => h ⟨a,e⟩)
theorem active_support (x y : Fin 4 → K) (hg : goodParams x y) (g : Fin 4) (z : actualCurve K)
    (H : activePointDivisor x y hg g z ≠ 0) :
    ∃ (a c : K) (hc : 4*c^3=a^6-1), (rrVariableDivisor y g).eval a=0 ∧ c=(rrVariableZ x y g).eval a ∧ fChart K (finitePoint a c hc)=z := by
  classical
  unfold activePointDivisor at H
  obtain ⟨a,ha⟩ := pointSum_nonzero_witness _ _ _ _ H
  have hr := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp a.property)
  exact ⟨a.val,_,active_root_formula x y g a hg hr,hr,rfl,ha⟩
theorem quartic_support (u : K) (hu : u^3=2) (g : ℕ) (n : ℤ) (z : actualCurve K)
    (H : quarticPointDivisor u hu g n z ≠ 0) :
    ∃ (a c : K) (hc : 4*c^3=a^6-1), a ∈ (quarticD u g).roots ∧ c=(quarticZ u g).eval a ∧ fChart K (finitePoint a c hc)=z := by
  classical
  unfold quarticPointDivisor at H
  obtain ⟨a,ha⟩ := pointSum_nonzero_witness _ _ _ _ H
  have hr := Multiset.mem_toFinset.mp a.property
  exact ⟨a.val,_,(RR1296D3Constants.actual_quartic_constants u a g hu hr).1,hr,rfl,ha⟩
theorem weier_support (u i : K) (hu : u^3=2) (hi : i^2= -1) (g : ℕ) (n : ℤ) (z : actualCurve K)
    (H : weierPointDivisor u i hu hi g n z ≠ 0) :
    ∃ (w a : K) (hc : 4*(a*w)^3=a^6-1), (weierD u i g).eval w=0 ∧ a^3=2*w^3 ∧ fChart K (finitePoint a (a*w) hc)=z := by
  classical
  unfold weierPointDivisor at H
  rw [Finsupp.finsetSum_apply] at H
  by_contra h
  apply H
  apply Finset.sum_eq_zero
  intro w hw
  apply pointSum_outside
  intro a ha
  exact h ⟨w.val,a.val,_,Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp w.property),cube_root_mem a.property,ha⟩
#print axioms active_support
#print axioms quartic_support
#print axioms weier_support
end RR1296D3ActualSupportExtract

