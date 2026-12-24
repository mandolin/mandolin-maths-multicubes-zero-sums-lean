import RR1296D3ActualOverlapEquiv
import RR1296D3ActualTwoChartRegular
namespace RR1296D3ActualOverlapRegular
open Polynomial RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine
open RR1296D3TwoChartUniversal RR1296D3ActualOverlap RR1296D3ActualOverlapEquiv
open RR1296D3ActualAffinePoleSpace RR1296D3InfinityPoleIff
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem power_shift {R : Type*} [CommRing R] (t si w : R)
    (h : t*si=1) (m a j : Nat) (hm : a+2*j ≤ m) :
    t^m*si^a*(w*si^2)^j=t^(m-a-2*j)*w^j := by
  have H : m=(m-a-2*j)+(a+2*j) := by omega
  have H1 : t^(a+2*j)*si^(a+2*j)=1 := by rw [←mul_pow,h,one_pow]
  calc
    _=t^m*si^(a+2*j)*w^j := by rw [mul_pow,←pow_mul,pow_add]; ring
    _=(t^(m-a-2*j)*t^(a+2*j))*si^(a+2*j)*w^j := by rw [←pow_add,←H]
    _=t^(m-a-2*j)*(t^(a+2*j)*si^(a+2*j))*w^j := by ring
    _=_ := by rw [H1,mul_one]
theorem polynomial_expand_fin (p : Polynomial K) (n : Nat) (h : p.natDegree<n) :
    p=∑ a : Fin n, Polynomial.C (p.coeff a.val)*Polynomial.X^a.val := by
  let f : Nat → Polynomial K := fun a => Polynomial.C (p.coeff a)*Polynomial.X^a
  change p=∑ a : Fin n, f a.val
  rw [Fin.sum_univ_eq_sum_range]
  exact p.as_sum_range_C_mul_X_pow' h
theorem normalized_overlap_equality (m : Nat) (hm : 4 ≤ m) (p : Fin 3 → Polynomial K)
    (hp : capped m p) :
    (it (K:=K))^m * overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) ((normalEquiv (K:=K)).symm p)) =
      algebraMap (InfinityAffine K) (InfinityOverlap K) (normalizedInfinityAffine m p) := by
  rw [normalEquiv_symm,normalizedInfinityAffine]
  simp only [map_sum,map_mul,map_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hd : (p j).natDegree < m-2*j.val+1 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro a ha
    have hj := j.isLt
    exact hp j a (by omega)
  nth_rw 1 [polynomial_expand_fin (p j) (m-2*j.val+1) hd]
  unfold reversePoly
  simp only [map_sum,map_mul,map_pow,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have cA (c : K) : overlapForward
      (algebraMap (ActualAffine K) (FiniteOverlap K) (algebraMap (Polynomial K) (ActualAffine K) (C c))) =
      algebraMap K (InfinityOverlap K) c := by
    exact forward_const c
  have cB (c : K) : algebraMap (InfinityAffine K) (InfinityOverlap K)
      (algebraMap (Polynomial K) (InfinityAffine K) (C c)) = algebraMap K (InfinityOverlap K) c := by rfl
  rw [cA,cB]
  change it^m*(algebraMap K (InfinityOverlap K) ((p j).coeff a.val)*overlapForward (fs (K:=K))^a.val *
    overlapForward (fz (K:=K))^j.val) = algebraMap K (InfinityOverlap K) ((p j).coeff a.val) *
      it^(m-2*j.val-a.val)*iw^j.val
  rw [forward_fs,forward_fz]
  have ha : a.val+2*j.val ≤ m := by have H := a.isLt; have Hj := j.isLt; omega
  have H := power_shift it is (iw (K:=K)) it_is m a.val j.val ha
  have he : m-a.val-2*j.val=m-2*j.val-a.val := by omega
  rw [he] at H
  calc
    _ = algebraMap K (InfinityOverlap K) ((p j).coeff a.val)*(it^m * is^a.val * (iw*is^2)^j.val) := by ring
    _ = _ := by rw [H]; ring
theorem regular_overlap_exists (n : Nat) (hn : 4 ≤ n) (p : ActualAffine K) (hp : poleBound n p) :
    ∃ q : InfinityAffine K, it^n*overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) p) =
      algebraMap (InfinityAffine K) (InfinityOverlap K) q := by
  refine ⟨normalizedInfinityAffine n (normalEquiv p),?_⟩
  have H := normalized_overlap_equality n hn (normalEquiv p) ((poleBound_iff n hn p).mp hp)
  rwa [LinearEquiv.symm_apply_apply] at H
#print axioms normalized_overlap_equality
#print axioms regular_overlap_exists
end RR1296D3ActualOverlapRegular


