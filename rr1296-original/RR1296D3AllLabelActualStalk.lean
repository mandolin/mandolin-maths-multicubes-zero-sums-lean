import RR1296D3ActualStalkBlockConditions
import RR1296D3ActualStalkFixedSingle
namespace RR1296D3AllLabelActualStalk
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace RR1296D3ActualInfinityAffine
open RR1296D3ActualFixedActiveSections RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection RR1296D3ActualNegQuadraticBlocks
open RR1296D3ActualWeierstrassBlock RR1296D3ActiveCurvePoints RR1296D3QuarticJets RR1296D3InfinityFormalSection
open RR1296D3AllLabelLocalSections RR1296D3ActualStalkVanishing RR1296D3ActualStalkBlockConditions RR1296D3ActualStalkFixedSingle
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1000000
def allStalkConditions (u i a a' : K) (x y : Fin 4 → K) (b : RRLabel)
    (p : ActualAffine K) : Prop :=
  finiteStalkVanish 0 (-u/2) (3*(b.1 0).val) p ∧
  infinityStalkVanish (u/2) (3*(b.1 1).val) (normalizedInfinityAffine (rrN b) (normalEquiv p)) ∧
  ((b.1 2).val=1 → weierStalkVanishing u i 2 p) ∧
  ((b.1 3).val=1 → weierStalkVanishing u i 3 p) ∧
  finiteStalkVanish (-1:K) 0 (b.2 0).val p ∧
  finiteStalkVanish a 0 (b.2 1).val p ∧
  finiteStalkVanish a' 0 (b.2 1).val p ∧
  quarticStalkVanishing u b 6 p ∧ quarticStalkVanishing u b 7 p ∧
  finiteStalkVanish (1:K) 0 (rrL b) p ∧ (∀ g : Fin 4, activeStalkVanishing x y g p)
theorem all_label_stalk_iff (u i a a' : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (Z W S S' : PowerSeries K)
    (hz : PowerSeries.constantCoeff Z= -u/2)
    (hcZ : PowerSeries.C (4:K)*Z^3=localS (0:K)^6-1)
    (hw : PowerSeries.constantCoeff W=u/2)
    (hcW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6)
    (hs : PowerSeries.constantCoeff S=a) (hs' : PowerSeries.constantCoeff S'=a')
    (hq : a^2+a+1=0) (hq' : a'^2+a'+1=0) (hne : a≠a')
    (hcS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3)
    (hcS' : S'^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    (rrChartMatrix u i x y b).mulVec v=0 ↔ allStalkConditions u i a a' x y b (actualColumnPoleSpaceEquiv b v).val := by
  have H := all_label_local_iff u i a a' x y b v hu hi hg hx0 hx1 Z W S S' hz hcZ hw hcW hs hs' hq hq' hne hcS hcS'
  dsimp only at H
  rw [H]
  let p := (actualColumnPoleSpaceEquiv b v).val
  have hu0 : u≠0 := by intro H; rw [H] at hu; norm_num at hu
  have ho : 4*(-u/2)^3=(0:K)^6-1 := by rw [show 4*(-u/2)^3= -(u^3)/2 by ring,hu]; norm_num
  have hoo : -u/2≠0 := div_ne_zero (neg_ne_zero.mpr hu0) (by norm_num)
  have hinf : 4*(u/2)^3=1 := by rw [show 4*(u/2)^3=u^3/2 by ring,hu]; norm_num
  have H0 := single_finite_stalk_iff 0 (-u/2) ho hoo Z hz hcZ (3*(b.1 0).val) p
  have H1 := single_infinity_stalk_iff (u/2) hinf W hw hcW (3*(b.1 1).val) (normalizedInfinityAffine (rrN b) (normalEquiv p))
  rw [normalizedInfinityAffine_image] at H1
  have H2 := weierStalkVanishing_iff u i 2 p hu hi
  have H3 := weierStalkVanishing_iff u i 3 p hu hi
  have H4 := ramifiedStalkVanishing_iff (-1:K) (b.2 0).val p (by norm_num)
  have H5 := single_ramified_stalk_iff a (quadratic_sixth a hq) S hs hcS (b.2 1).val p
  have H5' := single_ramified_stalk_iff a' (quadratic_sixth a' hq') S' hs' hcS' (b.2 1).val p
  have H6 := quarticStalkVanishing_iff u b 6 p hu
  have H7 := quarticStalkVanishing_iff u b 7 p hu
  have H8 := ramifiedStalkVanishing_iff (1:K) (rrL b) p (by norm_num)
  have Ha := fun g => activeStalkVanishing_iff x y g p hg hx0 hx1
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ allStalkConditions u i a a' x y b p
  unfold allStalkConditions
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h5',h6,h7,h8,ha⟩
    exact ⟨H0.mp h0,H1.mp h1,fun h=>H2.mp (h2 h),fun h=>H3.mp (h3 h),H4.mp h4,H5.mp h5,H5'.mp h5',H6.mp h6,H7.mp h7,H8.mp h8,fun g=>(Ha g).mp (ha g)⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h5',h6,h7,h8,ha⟩
    exact ⟨H0.mpr h0,H1.mpr h1,fun h=>H2.mpr (h2 h),fun h=>H3.mpr (h3 h),H4.mpr h4,H5.mpr h5,H5'.mpr h5',H6.mpr h6,H7.mpr h7,H8.mpr h8,fun g=>(Ha g).mpr (ha g)⟩
#print axioms all_label_stalk_iff
end RR1296D3AllLabelActualStalk
