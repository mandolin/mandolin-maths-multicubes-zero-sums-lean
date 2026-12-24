import D5HasseCyclicThin
import D5QuadraticBaseChangeThin
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace D5HasseTensorThin
open Polynomial QuadraticAlgebra D5HasseThin D5HasseCyclicThin D5QuadraticBaseChangeThin
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section

variable (f:Polynomial ℚ)[Fact (Irreducible f)]
local notation "F" => AdjoinRoot f
local instance : NumberField F where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance
abbrev Q (A:F):=QuadraticAlgebra F (-A) 0

/-- Local norm in actual scalar extension of the exact quadratic
algebra, rather than an asserted modular or projective surrogate. -/
def FiniteTensorNorms (A B:F):Prop:=
  ∀ v:HeightOneSpectrum (𝓞 F),
    ∃ t:v.adicCompletion F ⊗[F] Q f A,
      Algebra.norm (v.adicCompletion F) t=FinitePlace.embedding v B

def RealTensorNorms (A B:F):Prop:=∀ j:F→+*ℝ,
  letI:Algebra F ℝ:=j.toAlgebra
  ∃ t:ℝ ⊗[F] Q f A,Algebra.norm ℝ t=j B

def ComplexTensorNorms (A B:F):Prop:=∀ j:F→+*ℂ,
  letI:Algebra F ℂ:=j.toAlgebra
  ∃ t:ℂ ⊗[F] Q f A,Algebra.norm ℂ t=j B

theorem finite_embedding_eq_map (v:HeightOneSpectrum (𝓞 F))(x:F):
    FinitePlace.embedding v x=algebraMap F (v.adicCompletion F) x:=by
  rw [FinitePlace.embedding_apply,HeightOneSpectrum.algebraMap_adicCompletion]
  simp

theorem actual_finite_tensor_norms (A B:F)(h:FiniteNorms f A B):
    FiniteTensorNorms f A B:=by
  intro v
  obtain ⟨x,y,hxy⟩:=h v
  exact tensor_norm_of_coords (-A) x y (FinitePlace.embedding v B) (by
    rw [map_neg,←finite_embedding_eq_map f v A]
    simpa only [neg_mul,sub_neg_eq_add] using hxy)

theorem actual_real_tensor_norms (A B:F)(h:RealNorms f A B):
    RealTensorNorms f A B:=by
  intro j
  letI:Algebra F ℝ:=j.toAlgebra
  obtain ⟨x,y,hxy⟩:=h j
  apply tensor_norm_of_coords (-A) x y (j B)
  change x^2-j (-A)*y^2=j B
  simpa only [map_neg,neg_mul,sub_neg_eq_add] using hxy

/-- Complex places always receive an actual norm preimage. No missing
universal norm family at the archimedean complex places. -/
theorem actual_complex_tensor_norms (A B:F):
    ComplexTensorNorms f A B:=by
  intro j
  letI:Algebra F ℂ:=j.toAlgebra
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq (j B) (by decide:0<2)
  apply tensor_norm_of_coords (-A) x 0 (j B)
  simpa using hx

theorem nonsplit_fact (A:F)(hNS:¬∃ j:F,j^2= -A):
    ∀ r:F,r^2≠ -A+0*r:=by
  intro r hr
  exact hNS ⟨r,by simpa using hr⟩

/-- Precise external global norm principle for the original one pair;
the actual quadratic field, Galois/cyclic structure, finite, real,
and complex tensor norm witnesses are ALL explicit arguments.
This definition does NOT assert the global norm theorem. -/
def SpecificTensorHasse (A B:F):Prop:=
  A≠0→B≠0→∀ hNS:¬∃ j:F,j^2= -A,
    letI:Fact (∀ r:F,r^2≠ -A+0*r):=⟨nonsplit_fact f A hNS⟩
    IsGalois F (Q f A)→IsCyclic (Q f A ≃ₐ[F] Q f A)→
    FiniteTensorNorms f A B→RealTensorNorms f A B→ComplexTensorNorms f A B→
    ∃ w:Q f A,Algebra.norm F w=B

theorem scalar_hasse_from_tensor (A C0 Z:ℚ)
    (law:SpecificTensorHasse f (ScalarA f A) (ScalarBeta f C0 Z)):
    SpecificHasse f A C0 Z:=by
  let a:=ScalarA f A
  let b:=ScalarBeta f C0 Z
  intro hA hB hNS hFin hReal
  letI:Fact (∀r:F,r^2≠ -a+0*r):=⟨nonsplit_fact f a hNS⟩
  obtain ⟨w,hw⟩:=law hA hB hNS
    (quadratic_isGalois a)
    (quadratic_isCyclic a)
    (actual_finite_tensor_norms f a b hFin)
    (actual_real_tensor_norms f a b hReal)
    (actual_complex_tensor_norms f a b)
  have E:Algebra.norm F w=w.norm:=by
    rw [Algebra.norm_apply]
    exact QuadraticAlgebra.det_toLinearMap_eq_norm w
  rw [E] at hw
  refine ⟨w.re,w.im,?_⟩
  change w.re*w.re+0*w.re*w.im-(-a)*w.im*w.im=b at hw
  change w.re^2+a*w.im^2=b
  linear_combination hw

/-- The actual irreducible cubic base and cyclic quadratic
extension; the sole external norm law is formulated on the actual
tensor norms at every place. -/
theorem single_actual_tensor_hasse (d A C0 Z:ℚ)[Fact (Irreducible (cubicP d))]
    (hA:A≠0)(hc:C0≠0)(hz:Z^3-d≠0)
    (hNS:¬∃ j:B d,j^2= -ScalarA (cubicP d) A)
    (law:SpecificTensorHasse (cubicP d) (ScalarA (cubicP d) A) (ScalarBeta (cubicP d) C0 Z))
    (hFin:∀(p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      ∃ w:Six (d:ℚ_[p]) (A:ℚ_[p]),w*star w=beta (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p]))
    (hReal:∃ w:Six (d:ℝ) (A:ℝ),w*star w=beta (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ)):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=
  single_actual_six d A C0 Z hA hc hz hNS
    (scalar_hasse_from_tensor (cubicP d) A C0 Z law) hFin hReal

#print axioms finite_embedding_eq_map
#print axioms actual_finite_tensor_norms
#print axioms actual_real_tensor_norms
#print axioms actual_complex_tensor_norms
#print axioms nonsplit_fact
#print axioms SpecificTensorHasse
#print axioms scalar_hasse_from_tensor
#print axioms single_actual_tensor_hasse
end
end D5HasseTensorThin

