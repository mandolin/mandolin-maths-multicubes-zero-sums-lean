import RR1296D3PointSumVanish
import RR1296D3ActualPointwiseStalk
import RR1296D3ActualStalkBlockConditions
namespace RR1296D3ActualBlockDivisorVanish
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualNumericalPointInjective RR1296D3PointSumVanish RR1296D3ActualPointwiseStalk
open RR1296D3ActualStalkVanishing RR1296D3ActualWeierstrassGeometry RR1296D3ActiveCurvePoints RR1296D3ActualStalkBlockConditions RR1296D3Quartic RR1296D3Bridge
open scoped BigOperators
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def divisorStalkVanish (p : ActualAffine K) (q : InfinityAffine K) (E : ↥(actualCurve K) →₀ ℤ) : Prop :=
  ∀ z : actualCurve K, pointwiseStalkVanish p q z (E z).toNat
theorem onePoint_finite_iff (p : ActualAffine K) (q : InfinityAffine K) (a c : K) (h : 4*c^3=a^6-1) (n : ℕ) :
    finiteStalkVanish a c n p ↔ divisorStalkVanish p q (pointDiv (fChart K (finitePoint a c h)) n) := by
  classical
  rw [←pointwiseStalkVanish_finite_iff p q a c h]
  constructor
  · intro H z
    by_cases he : fChart K (finitePoint a c h)=z
    · subst z; simpa [pointDiv,Finsupp.single_apply] using H
    · have hz : pointDiv (fChart K (finitePoint a c h)) (n:ℤ) z=0 := by simp [pointDiv,Finsupp.single_apply,he]
      rw [hz]; exact pointwiseStalkVanish_zero p q z
  · intro H
    simpa [pointDiv,Finsupp.single_apply] using H (fChart K (finitePoint a c h))
theorem onePoint_infinity_iff (p : ActualAffine K) (q : InfinityAffine K) (c : K) (h : 4*c^3=1) (n : ℕ) :
    infinityStalkVanish c n q ↔ divisorStalkVanish p q (pointDiv (iChart K (infinityPoint c h)) n) := by
  classical
  rw [←pointwiseStalkVanish_infinity_iff p q c h]
  constructor
  · intro H z
    by_cases he : iChart K (infinityPoint c h)=z
    · subst z; simpa [pointDiv,Finsupp.single_apply] using H
    · have hz : pointDiv (iChart K (infinityPoint c h)) (n:ℤ) z=0 := by simp [pointDiv,Finsupp.single_apply,he]
      rw [hz]; exact pointwiseStalkVanish_zero p q z
  · intro H
    simpa [pointDiv,Finsupp.single_apply] using H (iChart K (infinityPoint c h))
theorem activePointDivisor_stalk_iff (x y : Fin 4 → K) (hg : goodParams x y) (g : Fin 4)
    (p : ActualAffine K) (q : InfinityAffine K) : activeStalkVanishing x y g p ↔ divisorStalkVanish p q (activePointDivisor x y hg g) := by
  classical
  let R := (rrVariableDivisor y g).roots.toFinset
  let f : ∀ a∈R, actualCurve K := fun a ha => fChart K (finitePoint a ((rrVariableZ x y g).eval a) (active_root_formula x y g a hg (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha))))
  have hf : Function.Injective (fun a : R => f a.val a.property) := by
    intro a b H
    apply Subtype.ext
    exact (actual_finite_coords H).1
  have H := pointSum_condition_iff R f 1 hf (pointwiseStalkVanish p q) (pointwiseStalkVanish_zero p q)
  change (∀ a : R, pointwiseStalkVanish p q (f a.val a.property) 1) ↔ divisorStalkVanish p q (activePointDivisor x y hg g) at H
  rw [←H]
  unfold activeStalkVanishing
  constructor
  · intro hh a
    exact (pointwiseStalkVanish_finite_iff p q a.val _ _ 1).mpr (hh a.val (Multiset.mem_toFinset.mp a.property))
  · intro hh a ha
    let aa : R := ⟨a,Multiset.mem_toFinset.mpr ha⟩
    exact (pointwiseStalkVanish_finite_iff p q a _ _ 1).mp (hh aa)
theorem quarticPointDivisor_stalk_iff (u : K) (hu : u^3=2) (b : RRLabel) (g : Fin 9)
    (p : ActualAffine K) (q : InfinityAffine K) : quarticStalkVanishing u b g p ↔ divisorStalkVanish p q (quarticPointDivisor u hu g.val (qOrder b g.val)) := by
  classical
  let R := (quarticD u g.val).roots.toFinset
  let f : ∀ a∈R, actualCurve K := fun a ha => fChart K (finitePoint a ((quarticZ u g.val).eval a) (RR1296D3Constants.actual_quartic_constants u a g.val hu (Multiset.mem_toFinset.mp ha)).1)
  have hf : Function.Injective (fun a : R => f a.val a.property) := by
    intro a b H; apply Subtype.ext; exact (actual_finite_coords H).1
  have H := pointSum_condition_iff R f (qOrder b g.val) hf (pointwiseStalkVanish p q) (pointwiseStalkVanish_zero p q)
  change (∀ a : R, pointwiseStalkVanish p q (f a.val a.property) (qOrder b g.val)) ↔ divisorStalkVanish p q (quarticPointDivisor u hu g.val (qOrder b g.val)) at H
  rw [←H]
  unfold quarticStalkVanishing
  constructor
  · intro hh a
    exact (pointwiseStalkVanish_finite_iff p q a.val _ _ _).mpr (hh a.val (Multiset.mem_toFinset.mp a.property))
  · intro hh a ha
    let aa : R := ⟨a,Multiset.mem_toFinset.mpr ha⟩
    exact (pointwiseStalkVanish_finite_iff p q a _ _ _).mp (hh aa)
#print axioms onePoint_finite_iff
#print axioms onePoint_infinity_iff
#print axioms activePointDivisor_stalk_iff
#print axioms quarticPointDivisor_stalk_iff
end RR1296D3ActualBlockDivisorVanish
