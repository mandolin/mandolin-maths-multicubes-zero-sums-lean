import RR1296D3ActualLocalFinrank
namespace RR1296D3ActualInfinityAffine
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3InfinityAffineMap RR1296D3InfinityAffineRaw RR1296D3InfinityFormalSection
open RR1296D3InfinityLeadingNonCancellation RR1296D3InfinityLaurent
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K] [CharZero K]
noncomputable def infinityBottom : Polynomial K := Polynomial.C (1/4:K)*(1-Polynomial.X^6)
noncomputable def infinityCurvePoly : Polynomial (Polynomial K) := Polynomial.X^3-Polynomial.C (infinityBottom (K:=K))
abbrev InfinityAffine (K : Type*) [Field K] [CharZero K] := AdjoinRoot (infinityCurvePoly (K:=K))
noncomputable def infinityBaseEval : Polynomial K →+* PowerSeries K :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X
theorem infinity_eval_zero (W : PowerSeries K)
    (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    (infinityCurvePoly (K:=K)).eval₂ infinityBaseEval W=0 := by
  unfold infinityCurvePoly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  apply sub_eq_zero.mpr
  change W^3=(infinityBottom (K:=K)).eval₂ PowerSeries.C PowerSeries.X
  rw [infinityBottom,eval₂_mul,eval₂_C,eval₂_sub,eval₂_one,eval₂_pow,eval₂_X,←hc,←mul_assoc,←map_mul]
  norm_num
noncomputable def infinityAffineToSeries (W : PowerSeries K)
    (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) : InfinityAffine K →+* PowerSeries K :=
  AdjoinRoot.lift infinityBaseEval W (infinity_eval_zero W hc)
theorem infinity_root_image (W : PowerSeries K)
    (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    infinityAffineToSeries W hc (AdjoinRoot.root (infinityCurvePoly (K:=K)))=W :=
  AdjoinRoot.lift_root _
theorem infinity_base_image (W : PowerSeries K)
    (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) (p : Polynomial K) :
    infinityAffineToSeries W hc (algebraMap (Polynomial K) (InfinityAffine K) p)=infinityBaseEval p := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_of _
noncomputable def reversePoly (m : Nat) (j : Fin 3) (p : Polynomial K) : Polynomial K :=
  ∑ a : Fin (m-2*j.val+1), Polynomial.C (p.coeff a.val)*Polynomial.X^(m-2*j.val-a.val)
noncomputable def normalizedInfinityAffine (m : Nat) (p : Fin 3 → Polynomial K) : InfinityAffine K :=
  ∑ j : Fin 3, algebraMap (Polynomial K) (InfinityAffine K) (reversePoly m j (p j)) *
    (AdjoinRoot.root (infinityCurvePoly (K:=K)))^j.val
theorem normalizedInfinityAffine_image (m : Nat) (p : Fin 3 → Polynomial K) (W : PowerSeries K)
    (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    infinityAffineToSeries W hc (normalizedInfinityAffine m p)=normalizedAt m p W := by
  unfold normalizedInfinityAffine normalizedAt
  rw [map_sum]
  simp only [map_mul,map_pow,infinity_base_image,infinity_root_image]
  apply Finset.sum_congr rfl
  intro j _
  unfold reversePoly
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul,map_pow]
  change (Polynomial.C ((p j).coeff a.val)).eval₂ PowerSeries.C PowerSeries.X *
    (Polynomial.X.eval₂ PowerSeries.C PowerSeries.X)^(m-2*j.val-a.val)*W^j.val=_
  rw [eval₂_C,eval₂_X]
#print axioms infinity_eval_zero
#print axioms normalizedInfinityAffine_image
end RR1296D3ActualInfinityAffine
