import RR1296D3ActualInfinityAffine
namespace RR1296D3ActualTwoChartRegular
open Polynomial RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3InfinityAffineMap RR1296D3InfinityAffineRaw RR1296D3InfinityFormalSection
open RR1296D3InfinityLeadingNonCancellation RR1296D3InfinityLaurent RR1296D3InfinityPoleIff
open RR1296D3ActualInfinityAffine HahnSeries
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
def regularInfinityRepresentation (n : Nat) (p : ActualAffine K) (q : InfinityAffine K) : Prop :=
  ∀ a ∈ (infinityResiduePoly (K:=K)).roots, ∀ W : PowerSeries K,
    PowerSeries.constantCoeff W=a →
    ∀ hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6,
      single (n:ℤ) (1:K)*actualAffineToLaurent W hc p =
        ((infinityAffineToSeries W hc q : PowerSeries K) : LaurentSeries K)
theorem poleBound_iff_regular_infinity (n : Nat) (hn : 4 ≤ n) (p : ActualAffine K) :
    poleBound n p ↔ ∃ q : InfinityAffine K, regularInfinityRepresentation n p q := by
  constructor
  · intro h
    have hp : capped n (normalEquiv p) := (poleBound_iff n hn p).mp h
    refine ⟨normalizedInfinityAffine n (normalEquiv p),?_⟩
    intro a ha W hw hc
    rw [normalizedInfinityAffine_image]
    have H := actual_map_eq_raw n hn (normalEquiv p) hp W hc
    rw [LinearEquiv.symm_apply_apply] at H
    rw [H,normalization n hn]
  · rintro ⟨q,hq⟩ a ha W hw hc k hk
    have H := congrArg (fun z : LaurentSeries K => z.coeff (k+(n:ℤ))) (hq a ha W hw hc)
    have H' : k+(n:ℤ)<0 := by omega
    simp only [HahnSeries.coeff_single_mul,one_mul,PowerSeries.coeff_coe,if_pos H'] at H
    convert H using 2 <;> omega
#print axioms poleBound_iff_regular_infinity
end RR1296D3ActualTwoChartRegular
