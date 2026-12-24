import D5ActualAllPlaces
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.NormTrace
namespace D5AtlasRawLocalRecLaw
open Polynomial QuadraticAlgebra D5ActualAllPlaces D5NormCoeffExact D5SixNormBridge D5CubicNormMap D5ActualNormQuotient D5SmallPrimeNormClass D5ActualNormGroups
variable {K:Type*}[Field K]
theorem nonsquare_up (d A:K)(h:¬∃ j:K,j^2= -A):
    ¬∃ j:B d,j^2= -(AdjoinRoot.of (cubicP d) A):=by
  intro E
  obtain ⟨j,hj⟩:=E
  have hA:A≠0:=by intro HA;apply h;exact ⟨0,by simp [HA]⟩
  have H:=congrArg (normMap d) hj
  rw [map_pow,←map_neg,normMap_of] at H
  apply h
  refine ⟨normMap d j/(-A),?_⟩
  rw [div_pow,H]
  field_simp
  <;> ring
/-- Mathlib determinant theorem for the exact norm appearing in
    normGroup; this is the usual finite-extension field norm. -/
theorem norm_eq_determinant (A:K)(z:Q A):
    (DistribSMul.toLinearMap K (Q A) z).det=QuadraticAlgebra.norm z:=
  QuadraticAlgebra.det_toLinearMap_eq_norm z

variable (p:ℕ)[Fact p.Prime]
/-- EXACT external LOCAL NORM INDEX theorem: for every finite field
    extension L/Qp and every quadratic nonsplit parameter A, the
    multiplicative norm quotient of L[sqrt(-A)] has index 2.
    This is a proposition argument, NOT asserted or introduced as axiom. -/
def IndexLaw:Prop:=∀ (L:Type)[Field L][Algebra ℚ_[p] L][FiniteDimensional ℚ_[p] L],
    ∀ A:L,(¬∃ j:L,j^2= -A)→Finite (QBase A)∧Nat.card (QBase A)=2

/-- The standard norm-index theorem is sufficient for the existing
    LocalRec interface. Nonsplitness survives the actual cubic
    extension via the already-verified cubic norm, not a hidden
    additional local field assumption. -/
theorem localRec_of_index (law:IndexLaw p):LocalRec p:=by
  intro r hirr hns
  let d:ℚ_[p]:= -(((r:ℚ_[p])^3+1)/4)
  let A:ℚ_[p]:=r
  have hi:Irreducible (cubicP d):=hirr
  letI:Fact (Irreducible (cubicP d)):=⟨hi⟩
  letI:Field (B d):=inferInstanceAs (Field (AdjoinRoot (cubicP d)))
  have hm:(cubicP d).Monic:=monic_X_pow_sub_C _ (by decide:3≠0)
  letI:FiniteDimensional ℚ_[p] (B d):=hm.finite_adjoinRoot
  obtain ⟨f1,c1⟩:=law (ℚ_[p]) A hns
  obtain ⟨f2,c2⟩:=law (B d) (AdjoinRoot.of (cubicP d) A) (nonsquare_up d A hns)
  exact ⟨f1,f2,c1,c2⟩
#print axioms nonsquare_up
#print axioms norm_eq_determinant
#print axioms localRec_of_index
end D5AtlasRawLocalRecLaw

