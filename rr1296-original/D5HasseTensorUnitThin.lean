import D5HasseTensorThin
namespace D5HasseTensorUnitThin
open Polynomial QuadraticAlgebra D5HasseThin D5HasseCyclicThin D5QuadraticBaseChangeThin
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section

/-- A nonzero actual relative norm forces a unit of the whole local
tensor algebra, even when that quadratic algebra is split. -/
theorem tensor_isUnit_of_norm_ne_zero {K E:Type*}[Field K][Field E][Algebra K E]
    (a:K)(t:E⊗[K]QuadraticAlgebra K a 0)(h:Algebra.norm E t≠0):IsUnit t:=by
  let e:=baseChange (K:=K) (E:=E) a
  have H:Algebra.norm E (e t)=Algebra.norm E t:=Algebra.norm_eq_of_algEquiv e t
  have H':Algebra.norm E (e t)=(e t).norm:=by
    rw [Algebra.norm_apply]
    exact QuadraticAlgebra.det_toLinearMap_eq_norm _
  have hu:IsUnit (e t).norm:=isUnit_iff_ne_zero.mpr (by rw [←H',H];exact h)
  have hq:IsUnit (e t):=QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr hu
  have ht:=hq.map e.symm.toRingHom
  simpa using ht

variable (f:Polynomial ℚ)[Fact (Irreducible f)]
local notation "F" => AdjoinRoot f
local instance : NumberField F where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance
local notation "Q" => D5HasseTensorThin.Q f

def FiniteUnitTensorNorms (A B:F):Prop:=
  ∀ v:HeightOneSpectrum (𝓞 F),
    ∃ t:v.adicCompletion F⊗[F] Q A, IsUnit t ∧
      Algebra.norm (v.adicCompletion F) t=FinitePlace.embedding v B

def RealUnitTensorNorms (A B:F):Prop:=∀ j:F→+*ℝ,
  letI:Algebra F ℝ:=j.toAlgebra
  ∃ t:ℝ⊗[F]Q A,IsUnit t ∧ Algebra.norm ℝ t=j B

def ComplexUnitTensorNorms (A B:F):Prop:=∀ j:F→+*ℂ,
  letI:Algebra F ℂ:=j.toAlgebra
  ∃ t:ℂ⊗[F]Q A,IsUnit t ∧ Algebra.norm ℂ t=j B

theorem finite_unit_norms (A B:F)(hB:B≠0)
    (h:D5HasseTensorThin.FiniteTensorNorms f A B):FiniteUnitTensorNorms f A B:=by
  intro v
  obtain ⟨t,ht⟩:=h v
  have H:Algebra.norm (v.adicCompletion F) t≠0:=by
    rw [ht]
    simpa only [map_zero] using (FinitePlace.embedding v).injective.ne hB
  exact ⟨t,tensor_isUnit_of_norm_ne_zero (-A) t H,ht⟩

theorem real_unit_norms (A B:F)(hB:B≠0)
    (h:D5HasseTensorThin.RealTensorNorms f A B):RealUnitTensorNorms f A B:=by
  intro j
  letI:Algebra F ℝ:=j.toAlgebra
  obtain ⟨t,ht⟩:=h j
  have H:Algebra.norm ℝ t≠0:=by
    rw [ht]
    simpa only [map_zero] using j.injective.ne hB
  exact ⟨t,tensor_isUnit_of_norm_ne_zero (-A) t H,ht⟩

theorem complex_unit_norms (A B:F)(hB:B≠0)
    (h:D5HasseTensorThin.ComplexTensorNorms f A B):ComplexUnitTensorNorms f A B:=by
  intro j
  letI:Algebra F ℂ:=j.toAlgebra
  obtain ⟨t,ht⟩:=h j
  have H:Algebra.norm ℂ t≠0:=by
    rw [ht]
    simpa only [map_zero] using j.injective.ne hB
  exact ⟨t,tensor_isUnit_of_norm_ne_zero (-A) t H,ht⟩

/-- The true form of the external Hasse norm principle: preimages in
the unit groups of all actual basechanged local algebras; one global
unit in the same actual cyclic extension. -/
def SpecificUnitTensorHasse (A B:F):Prop:=
  A≠0→B≠0→∀ hNS:¬∃ j:F,j^2= -A,
    letI:Fact (∀ r:F,r^2≠ -A+0*r):=⟨D5HasseTensorThin.nonsplit_fact f A hNS⟩
    IsGalois F (Q A)→IsCyclic (Q A ≃ₐ[F]Q A)→
    FiniteUnitTensorNorms f A B→RealUnitTensorNorms f A B→ComplexUnitTensorNorms f A B→
    ∃ w:Q A,IsUnit w ∧ Algebra.norm F w=B

/-- Ordinary Hasse input now only one external law at actual units.
No separate local existence/conversion or completion premise. -/
theorem tensor_hasse_of_unit_hasse (A B:F)
    (law:SpecificUnitTensorHasse f A B):D5HasseTensorThin.SpecificTensorHasse f A B:=by
  intro hA hB hNS
  letI:Fact (∀ r:F,r^2≠ -A+0*r):=⟨D5HasseTensorThin.nonsplit_fact f A hNS⟩
  intro hGal hCyc hf hr hc
  obtain ⟨w,_,hw⟩:=law hA hB hNS hGal hCyc
    (finite_unit_norms f A B hB hf)
    (real_unit_norms f A B hB hr)
    (complex_unit_norms f A B hB hc)
  exact ⟨w,hw⟩

theorem single_actual_unit_tensor_hasse (d A C0 Z:ℚ)[Fact (Irreducible (cubicP d))]
    (hA:A≠0)(hc:C0≠0)(hz:Z^3-d≠0)
    (hNS:¬∃ j:B d,j^2= -ScalarA (cubicP d) A)
    (law:SpecificUnitTensorHasse (cubicP d) (ScalarA (cubicP d) A) (ScalarBeta (cubicP d) C0 Z))
    (hFin:∀(p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      ∃ w:Six (d:ℚ_[p]) (A:ℚ_[p]),w*star w=beta (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p]))
    (hReal:∃ w:Six (d:ℝ) (A:ℝ),w*star w=beta (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ)):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=
  D5HasseTensorThin.single_actual_tensor_hasse d A C0 Z hA hc hz hNS
    (tensor_hasse_of_unit_hasse (cubicP d) _ _ law) hFin hReal

#print axioms tensor_isUnit_of_norm_ne_zero
#print axioms finite_unit_norms
#print axioms real_unit_norms
#print axioms complex_unit_norms
#print axioms SpecificUnitTensorHasse
#print axioms tensor_hasse_of_unit_hasse
#print axioms single_actual_unit_tensor_hasse
end
end D5HasseTensorUnitThin

