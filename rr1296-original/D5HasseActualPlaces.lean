import D5ActualLocalProjection
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
namespace D5HasseActualPlaces
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
open D5ActualLocalProjection D5ResidueCubic
open scoped NumberField
open NumberField IsDedekindDomain HeightOneSpectrum
variable (f:Polynomial ℚ)[Fact (Irreducible f)]
local notation "F" => AdjoinRoot f
local instance : NumberField F where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance

/-- Every actual irreducible factor root satisfies the same cubic. -/
theorem actual_root_cube (d:ℚ)(hf:f∣cub d):
    (AdjoinRoot.root f)^3=AdjoinRoot.of f d:=by
  have H:AdjoinRoot.mk f (cub d)=0:=AdjoinRoot.mk_eq_zero.mpr hf
  change AdjoinRoot.mk f ((Polynomial.X:Polynomial ℚ)^3-C d)=0 at H
  rw [map_sub,map_pow,AdjoinRoot.mk_C] at H
  exact sub_eq_zero.mp H

/-- Exact original root projection to every actual finite completion.
    The only input about completions is existence of the canonical
    underlying rational p-adic field embedding, not a norm premise. -/
theorem actual_factor_finite (d A C0 Z:ℚ)(hf:f∣cub d)
    (v:HeightOneSpectrum (𝓞 F))
    (p:ℕ)[Fact p.Prime](i:ℚ_[p]→+*v.adicCompletion F)
    (hW:∃ w:Six (d:ℚ_[p]) (A:ℚ_[p]),w*star w=beta (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p])):
    ∃ a b:v.adicCompletion F,a^2+(FinitePlace.embedding v (AdjoinRoot.of f A))*b^2=
      FinitePlace.embedding v (AdjoinRoot.of f C0)*(FinitePlace.embedding v (AdjoinRoot.of f Z)-FinitePlace.embedding v (AdjoinRoot.root f)):=by
  let j: F→+*v.adicCompletion F:=FinitePlace.embedding v
  have hcast (x:ℚ):i (x:ℚ_[p])=j (AdjoinRoot.of f x):=by
    rw [show AdjoinRoot.of f x=(x:F) by exact map_ratCast _ _,map_ratCast,map_ratCast]
  have H:(j (AdjoinRoot.root f))^3=i (d:ℚ_[p]):=by rw [←map_pow,actual_root_cube f d hf,hcast]
  obtain ⟨a,b,hab⟩:=same_factor_local i (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p]) (j (AdjoinRoot.root f)) H hW
  rw [hcast,hcast,hcast] at hab
  exact ⟨a,b,hab⟩

theorem actual_factor_real (d A C0 Z:ℚ)(hf:f∣cub d)(j:F→+*ℝ)
    (hW:∃ w:Six (d:ℝ) (A:ℝ),w*star w=beta (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ)):
    ∃ a b:ℝ,a^2+j (AdjoinRoot.of f A)*b^2=
      j (AdjoinRoot.of f C0)*(j (AdjoinRoot.of f Z)-j (AdjoinRoot.root f)):=by
  have hcast (x:ℚ): (x:ℝ)=j (AdjoinRoot.of f x):=by
    rw [show AdjoinRoot.of f x=(x:F) by exact map_ratCast _ _,map_ratCast]
  have H:(j (AdjoinRoot.root f))^3=(d:ℝ):=by rw [←map_pow,actual_root_cube f d hf,←hcast]
  obtain ⟨a,b,hab⟩:=same_factor_local (RingHom.id ℝ) (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ) (j (AdjoinRoot.root f)) H hW
  simp only [RingHom.id_apply] at hab
  rw [hcast,hcast,hcast] at hab
  exact ⟨a,b,hab⟩

#print axioms actual_root_cube
#print axioms actual_factor_finite
#print axioms actual_factor_real
end D5HasseActualPlaces
