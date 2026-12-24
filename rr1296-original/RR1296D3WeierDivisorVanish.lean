import RR1296D3ActualBlockDivisorVanish
import RR1296D3PointFamilyVanish
namespace RR1296D3WeierDivisorVanish
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualNumericalPointInjective RR1296D3PointFamilyVanish RR1296D3ActualPointwiseStalk
open RR1296D3ActualWeierstrassGeometry RR1296D3ActualStalkBlockConditions RR1296D3ActualStalkVanishing RR1296D3ActualBlockDivisorVanish
open scoped BigOperators
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
theorem weierPointDivisor_stalk_iff (u i : K) (hu : u^3=2) (hi : i^2= -1) (g : ℕ) (n : ℕ)
    (p : ActualAffine K) (q : InfinityAffine K) :
    (∀ w ∈ (weierD u i g).roots, ∀ s : K, s^3=2*w^3 → finiteStalkVanish s (s*w) n p) ↔
    divisorStalkVanish p q (weierPointDivisor u i hu hi g n) := by
  classical
  let R := (weierD u i g).roots.toFinset
  let S (w : R) := (X^3-C (2*w.val^3) : Polynomial K).roots.toFinset
  let I := Σ w : R, ↥(S w)
  let f : I → actualCurve K := fun a => fChart K (finitePoint a.2.val (a.2.val*a.1.val)
    (actual_weier_point u i a.1.val a.2.val g hu hi (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp a.1.property)) (cube_root_mem a.2.property)).1)
  have hf : Function.Injective f := by
    intro a b H
    have E := actual_finite_coords H
    change a.2.val=b.2.val ∧ a.2.val*a.1.val=b.2.val*b.1.val at E
    have hn := (actual_weier_point u i a.1.val a.2.val g hu hi (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp a.1.property)) (cube_root_mem a.2.property)).2
    have hs : a.2.val≠0 := by intro h; rw [h,zero_mul] at hn; exact hn rfl
    have hw : a.1.val=b.1.val := by
      apply mul_left_cancel₀ hs
      calc
        a.2.val*a.1.val = b.2.val*b.1.val := E.2
        _ = a.2.val*b.1.val := by rw [E.1]
    have hww : a.1=b.1 := Subtype.ext hw
    rcases a with ⟨wa,sa⟩
    rcases b with ⟨wb,sb⟩
    dsimp only at hww E
    subst wb
    have hss : sa=sb := Subtype.ext E.1
    subst sb
    rfl
  have HE : pointFamily f (n:ℤ)=weierPointDivisor u i hu hi g n := by
    unfold pointFamily weierPointDivisor pointSum
    rw [Fintype.sum_sigma]
  have H := pointFamily_condition_iff f n hf (pointwiseStalkVanish p q) (pointwiseStalkVanish_zero p q)
  rw [HE] at H
  change (∀ a : I, pointwiseStalkVanish p q (f a) n) ↔ divisorStalkVanish p q (weierPointDivisor u i hu hi g n) at H
  rw [←H]
  constructor
  · intro hh a
    exact (pointwiseStalkVanish_finite_iff p q a.2.val (a.2.val*a.1.val) _ n).mpr
      (hh a.1.val (Multiset.mem_toFinset.mp a.1.property) a.2.val (cube_root_mem a.2.property))
  · intro hh w hw s hs
    let ww : R := ⟨w,Multiset.mem_toFinset.mpr hw⟩
    have hroot : s ∈ S ww := by
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots (monic_X_pow_sub_C _ (by decide : 3≠0)).ne_zero).mpr
      change (X^3-C (2*w^3) : Polynomial K).eval s=0
      simp [hs]
    let aa : I := ⟨ww,⟨s,hroot⟩⟩
    exact (pointwiseStalkVanish_finite_iff p q s (s*w) _ n).mp (hh aa)
#print axioms weierPointDivisor_stalk_iff
end RR1296D3WeierDivisorVanish
