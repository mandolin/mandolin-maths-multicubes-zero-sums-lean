import D5HasseActualPlaces
import D5ActualHasseFactors
namespace D5HasseFromActualPlaces
open Polynomial D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge D5ResidueCubic
open D5HasseActualPlaces
open scoped NumberField
open NumberField IsDedekindDomain HeightOneSpectrum
variable (f:Polynomial ℚ)[Fact (Irreducible f)]
local notation "F" => AdjoinRoot f
local instance : NumberField F where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance

/-- Exact local quadratic norm witnesses at every actual place of this
    particular global cubic factor. -/
def FiniteNorms (A B:F):Prop:=∀ v:HeightOneSpectrum (𝓞 F),
    ∃ x y:v.adicCompletion F,x^2+FinitePlace.embedding v A*y^2=FinitePlace.embedding v B

def RealNorms (A B:F):Prop:=∀ j:F→+*ℝ,∃ x y:ℝ,x^2+j A*y^2=j B

/-- Standard local embedding theorem, stated as explicit external
    hypothesis until the topology of the completions is connected in Lean. -/
def HasPadicEmbeddings:Prop:=∀ v:HeightOneSpectrum (𝓞 F),∃ p:ℕ,∃ hp:p.Prime,
    letI:Fact p.Prime:=⟨hp⟩
    Nonempty (ℚ_[p]→+*v.adicCompletion F)

/-- Standard Hasse norm theorem in actual factor F: all finite places
    and real embeddings suffice (complex places are automatic).
    Explicit assumption, not an axiom. -/
def HasseNormLaw:Prop:=∀ A B:F,A≠0→B≠0→
    FiniteNorms f A B→RealNorms f A B→∃ a b:F,a^2+A*b^2=B

theorem local_to_factor_hasse (d A C0 Z:ℚ)(hf:f∣cub d)
    (hA:A≠0)(hc:C0≠0)(hz:Z^3-d≠0)
    (hEmb:HasPadicEmbeddings f)(hLaw:HasseNormLaw f)
    (hFin:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      ∃ w:Six (d:ℚ_[p]) (A:ℚ_[p]),w*star w=beta (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p]))
    (hReal:∃ w:Six (d:ℝ) (A:ℝ),w*star w=beta (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ)):
    ∃ a b:F,a^2+AdjoinRoot.of f A*b^2=AdjoinRoot.of f C0*(AdjoinRoot.of f Z-AdjoinRoot.root f):=by
  let e:=AdjoinRoot.of f
  have hA':e A≠0:=by simpa only [map_zero] using e.injective.ne hA
  have hC':e C0≠0:=by simpa only [map_zero] using e.injective.ne hc
  have hZ':e Z-AdjoinRoot.root f≠0:=by
    intro E
    have H:=sub_eq_zero.mp E
    have HH:=congrArg (fun z:F=>z^3) H
    rw [←map_pow,actual_root_cube f d hf] at HH
    exact hz (sub_eq_zero.mpr (e.injective HH))
  apply hLaw (e A) (e C0*(e Z-AdjoinRoot.root f)) hA' (mul_ne_zero hC' hZ')
  · intro v
    obtain ⟨p,hp,⟨i⟩⟩:=hEmb v
    letI:Fact p.Prime:=⟨hp⟩
    obtain ⟨a,b,hab⟩:=actual_factor_finite f d A C0 Z hf v p i (hFin p hp)
    refine ⟨a,b,?_⟩
    simpa only [map_mul,map_sub] using hab
  · intro j
    obtain ⟨a,b,hab⟩:=actual_factor_real f d A C0 Z hf j hReal
    exact ⟨a,b,by simpa only [map_mul,map_sub] using hab⟩
#print axioms local_to_factor_hasse
end D5HasseFromActualPlaces
