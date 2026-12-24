import D5RayPrimeLocalization
import Mathlib.NumberTheory.NumberField.Basic
namespace D5RayCommonDenominator
open NumberField D5RayPrimeLocalization
open scoped NumberField
variable {L:Type*}[Field L][NumberField L]
/-- All finitely many source values (including desired inverses) have
one nonzero rational-integer denominator chosen before searching primes.
This does not depend on any selected residue prime. -/
theorem finite_denominator (s:Finset L):
    ∃n:ℤ,n≠0 ∧ ∀x∈s,∃a:𝓞 L,(a:L)=(n:L)*x:=by
  obtain ⟨n,hn,H⟩:=exists_integral_multiples ℤ ℚ s
  refine ⟨n,hn,?_⟩
  intro x hx
  have HH:IsIntegral ℤ ((n:L)*x):=by simpa [zsmul_eq_mul] using H x hx
  exact ⟨⟨(n:L)*x,HH⟩,rfl⟩
noncomputable def toField (n:ℤ)(hn:n≠0):Localization.Away (n:𝓞 L)→+*L:=
  awayMap (algebraMap (𝓞 L) L) (n:𝓞 L) (by simpa using (Int.cast_ne_zero.mpr hn : (n:L)≠0))
theorem toField_inj (n:ℤ)(hn:n≠0):Function.Injective (toField (L:=L) n hn):=
  awayMap_inj _ RingOfIntegers.coe_injective _ _
theorem lift_fraction (n:ℤ)(hn:n≠0)(x:L)(a:𝓞 L)(ha:(a:L)=(n:L)*x):
    toField n hn (frac (n:𝓞 L) a)=x:=by
  rw [toField,away_frac]
  change (a:L)/(algebraMap (𝓞 L) L (n:𝓞 L))=x
  rw [map_intCast,ha]
  field_simp

/-- All units whose inverses have been included in the same finite
integer-denominator model remain units in any common residue field. -/
theorem away_nonzero_from_inverse {K:Type*}[Field K](n:ℤ)(hn:n≠0)(r:Localization.Away (n:𝓞 L)→+*K)
    (x y:Localization.Away (n:𝓞 L))(hX:toField n hn x*toField n hn y=1):r x≠0:=by
  have H:x*y=1:=toField_inj n hn (by rw [map_mul,map_one,hX])
  have HH:=congrArg r H
  rw [map_mul,map_one] at HH
  intro h
  rw [h,zero_mul] at HH
  exact zero_ne_one HH
#print axioms finite_denominator
#print axioms toField_inj
#print axioms lift_fraction
#print axioms away_nonzero_from_inverse
end D5RayCommonDenominator

