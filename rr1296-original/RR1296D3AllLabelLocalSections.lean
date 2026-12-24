import RR1296D3ActualInfinityBlock
import RR1296D3ActualWeierstrassBlock
import RR1296D3ActualPositiveBranch
import RR1296D3ActiveSupportConditions
namespace RR1296D3AllLabelLocalSections
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualFixedActiveSections RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection
open RR1296D3ActualNegQuadraticBlocks RR1296D3ActualOriginInfinityBlocks RR1296D3ActualInfinityBlock
open RR1296D3ActualWeierstrassBlock RR1296D3ActualPositiveBranch RR1296D3ActualRamifiedExistence
open RR1296D3ActiveCurvePoints RR1296D3ActiveSupportConditions RR1296D3BlockExhaustion
open RR1296D3QuarticJets RR1296D3InfinityFormalSection RR1296D3ActualBoundedNormalForm
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem rrL_le_two (b : RRLabel) : rrL b≤2 := by
  unfold rrL rrH
  omega
theorem selected_weier_block_iff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Fin 9) (hg : g.val=2 ∨ g.val=3) (hu : u^3=2) (hi : i^2= -1) :
    blockZero u i x y b v g ↔
      (∀ j : Fin 4, j.val=g.val → (b.1 j).val=1 →
        weierVanishing u i g.val (actualColumnPoleSpaceEquiv b v).val) := by
  have hg4 : g.val<4 := by omega
  let j : Fin 4 := ⟨g.val,hg4⟩
  have H : rrSelectedRows b g=6*(b.1 j).val := by
    rcases hg with hh|hh
    · have he : g=⟨2,by decide⟩ := Fin.ext hh
      subst g
      rfl
    · have he : g=⟨3,by decide⟩ := Fin.ext hh
      subst g
      rfl
  have Hiff := actual_weier_six_iff u i x y b v g.val hg hu hi
  by_cases h1 : (b.1 j).val=1
  · unfold blockZero
    rw [H,h1,mul_one,Hiff]
    constructor
    · intro h k hk hk'; exact h
    · intro h; exact h j rfl h1
  · have h0 : (b.1 j).val=0 := by have hh := (b.1 j).isLt; omega
    unfold blockZero
    rw [H,h0,mul_zero]
    constructor
    · intro _ k hk hx
      have he : k=j := Fin.ext hk
      subst k
      omega
    · intro _ h hh; omega

theorem all_label_local_iff (u i a a' : K) (x y : Fin 4 → K)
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
    let p := (actualColumnPoleSpaceEquiv b v).val
    (rrChartMatrix u i x y b).mulVec v=0 ↔
      ((PowerSeries.X : PowerSeries K)^(3*(b.1 0).val) ∣ actualAffineToFinite 0 Z hcZ p) ∧
      ((PowerSeries.X : PowerSeries K)^(3*(b.1 1).val) ∣
        normalizedAt (rrN b) (normalEquiv p) W) ∧
      ((b.1 2).val=1 → weierVanishing u i 2 p) ∧
      ((b.1 3).val=1 → weierVanishing u i 3 p) ∧
      ramifiedVanishing (-1:K) (b.2 0).val p ∧
      ((PowerSeries.X : PowerSeries K)^(b.2 1).val ∣ actualAffineToRamified S hcS p) ∧
      ((PowerSeries.X : PowerSeries K)^(b.2 1).val ∣ actualAffineToRamified S' hcS' p) ∧
      quarticVanishing u b 6 p ∧ quarticVanishing u b 7 p ∧
      ramifiedVanishing (1:K) (rrL b) p ∧ (∀ g : Fin 4, activeVanishing x y g p) := by
  dsimp only
  let p := (actualColumnPoleSpaceEquiv b v).val
  have H0 := origin_block_iff u i x y b v hu Z hz hcZ
  have H1 := infinity_block_iff u i x y b v hu W hw hcW
  have H1' : normalizedAt (rrN b) (normalEquiv p) W = infinityColumn b v W := by
    rw [infinityColumn_eq_normalized]
    change normalizedAt (rrN b) (normalEquiv ((normalEquiv (K:=K)).symm (actualCappedEquiv b v).val)) W=_
    rw [LinearEquiv.apply_symm_apply]
  rw [←H1'] at H1
  have H2 : blockZero u i x y b v 2 ↔ ((b.1 2).val=1 → weierVanishing u i 2 p) := by
    rw [selected_weier_block_iff u i x y b v 2 (by decide) hu hi]
    constructor
    · intro h hh; exact h 2 rfl hh
    · intro h j hj hh
      have he : j=2 := Fin.ext hj
      subst j
      exact h hh
  have H3 : blockZero u i x y b v 3 ↔ ((b.1 3).val=1 → weierVanishing u i 3 p) := by
    rw [selected_weier_block_iff u i x y b v 3 (by decide) hu hi]
    constructor
    · intro h hh; exact h 3 rfl hh
    · intro h j hj hh
      have he : j=3 := Fin.ext hj
      subst j
      exact h hh
  have H4 := actual_neg_block_iff u i x y b v
  have H5 := actual_quadratic_block_pair_one u i a a' x y b v S S' hs hs' hq hq' hne hcS hcS'
  have H6 := actual_quartic_block_iff u i x y b v 6 (by decide) hu
  have H7 := actual_quartic_block_iff u i x y b v 7 (by decide) hu
  have H8 : blockZero u i x y b v 8 ↔ ramifiedVanishing (1:K) (rrL b) p := by
    have he : rrSelectedRows b (8:Fin 9)=rrL b := rfl
    constructor
    · intro h T ht hct
      exact (positive_branch_block_iff u i x y b v (rrL b) (by have H := rrL_le_two b; omega) T ht hct).mp
        (by simpa only [blockZero,he,show (8:Fin 9).val=8 by decide] using h)
    · intro h
      obtain ⟨T,ht,hct⟩ := actual_ramified_branch_exists (1:K) (by norm_num)
      simpa only [blockZero,he,show (8:Fin 9).val=8 by decide] using
        (positive_branch_block_iff u i x y b v (rrL b) (by have H := rrL_le_two b; omega) T ht hct).mpr (h T ht hct)
  have Ha := fun g => actual_active_block_iff u i x y b v g hg
    (fun a ha => actual_active_Z_nonzero x y hg hx0 hx1 g a (Polynomial.isRoot_of_mem_roots ha))
  rw [all_chart_rows_by_thirteen_blocks]
  change ((∀ g : Fin 9, blockZero u i x y b v g) ∧ _) ↔ _
  constructor
  · rintro ⟨hf,ha⟩
    have h5 := H5.mp (hf 5)
    exact ⟨H0.mp (hf 0),H1.mp (hf 1),H2.mp (hf 2),H3.mp (hf 3),H4.mp (hf 4),
      h5.1,h5.2,H6.mp (hf 6),H7.mp (hf 7),H8.mp (hf 8),fun g => (Ha g).mp (ha g)⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h5',h6,h7,h8,ha⟩
    refine ⟨?_,fun g => (Ha g).mpr (ha g)⟩
    intro g
    fin_cases g
    · exact H0.mpr h0
    · exact H1.mpr h1
    · exact H2.mpr h2
    · exact H3.mpr h3
    · exact H4.mpr h4
    · exact H5.mpr ⟨h5,h5'⟩
    · exact H6.mpr h6
    · exact H7.mpr h7
    · exact H8.mpr h8
#print axioms selected_weier_block_iff
#print axioms all_label_local_iff
end RR1296D3AllLabelLocalSections
