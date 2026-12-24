import RR1296D3AllLabelFixedWitnesses
import RR1296D2Labels
namespace RR1296D3AllLabelLocalSix
open Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualFixedActiveSections RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection
open RR1296D3ActualNegQuadraticBlocks RR1296D3ActualWeierstrassBlock RR1296D3ActiveCurvePoints
open RR1296D3AllLabelFixedWitnesses RR1296D3AllLabelLocalSections RR1296D3InfinityFormalSection
open RR1296D2 Matrix
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def localCondition (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (p : ActualAffine K) : Prop :=
  let F := fixedData u hu
  ((PowerSeries.X : PowerSeries K)^(3*(b.1 0).val) ∣ actualAffineToFinite 0 F.Z F.hcZ p) ∧
  ((PowerSeries.X : PowerSeries K)^(3*(b.1 1).val) ∣
    normalizedAt (rrN b) (normalEquiv p) F.W) ∧
  ((b.1 2).val=1 → weierVanishing u i 2 p) ∧ ((b.1 3).val=1 → weierVanishing u i 3 p) ∧
  ramifiedVanishing (-1:K) (b.2 0).val p ∧
  ((PowerSeries.X : PowerSeries K)^(b.2 1).val ∣ actualAffineToRamified F.S F.hcS p) ∧
  ((PowerSeries.X : PowerSeries K)^(b.2 1).val ∣ actualAffineToRamified F.S' F.hcS' p) ∧
  quarticVanishing u b 6 p ∧ quarticVanishing u b 7 p ∧
  ramifiedVanishing (1:K) (rrL b) p ∧ (∀ g : Fin 4, activeVanishing x y g p)
theorem actual_kernel_iff_local (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (v : Fin (rrColumnCount (rrN b)) → K) :
    (rrChartMatrix u i x y b).mulVec v=0 ↔
      localCondition u i x y b hu (actualColumnPoleSpaceEquiv b v).val := by
  let F := fixedData u hu
  exact all_label_local_iff u i F.a F.a' x y b v hu hi hg hx0 hx1
    F.Z F.W F.S F.S' F.hz F.hcZ F.hw F.hcW F.hs F.hs' F.hq F.hq' F.hne F.hcS F.hcS'
noncomputable def localKernelEquiv (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) :
    {v : Fin (rrC b) → K // (rrChartMatrix u i x y b).mulVec v=0} ≃
      {p : {q : ActualAffine K // poleBound (rrN b) q} // localCondition u i x y b hu p.val} where
  toFun v := ⟨actualColumnPoleSpaceEquiv b v.val,
    (actual_kernel_iff_local u i x y b hu hi hg hx0 hx1 v.val).mp v.property⟩
  invFun p := ⟨(actualColumnPoleSpaceEquiv b).symm p.val,
    (actual_kernel_iff_local u i x y b hu hi hg hx0 hx1 ((actualColumnPoleSpaceEquiv b).symm p.val)).mpr
      (by rw [Equiv.apply_symm_apply]; exact p.property)⟩
  left_inv v := by apply Subtype.ext; exact Equiv.symm_apply_apply _ _
  right_inv p := by apply Subtype.ext; exact Equiv.apply_symm_apply _ _
noncomputable def allLabelSixLocalEquiv (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
    (Fin 6 → K) ≃ {p : {q : ActualAffine K // poleBound (rrN b) q} // localCondition u i x y b hu p.val} :=
  (rrLabelDetKernelEquiv b (rrChartMatrix u i x y b) hdet).trans
    (localKernelEquiv u i x y b hu hi hg hx0 hx1)
theorem six_parameters_replay (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) (t : Fin 6 → K) :
    (allLabelSixLocalEquiv u i x y b hu hi hg hx0 hx1 hdet).symm
      (allLabelSixLocalEquiv u i x y b hu hi hg hx0 hx1 hdet t)=t :=
  Equiv.symm_apply_apply _ _
theorem six_sections_replay (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0)
    (p : {p : {q : ActualAffine K // poleBound (rrN b) q} // localCondition u i x y b hu p.val}) :
    allLabelSixLocalEquiv u i x y b hu hi hg hx0 hx1 hdet
      ((allLabelSixLocalEquiv u i x y b hu hi hg hx0 hx1 hdet).symm p)=p :=
  Equiv.apply_symm_apply _ _
#print axioms actual_kernel_iff_local
#print axioms localKernelEquiv
#print axioms allLabelSixLocalEquiv
#print axioms six_parameters_replay
#print axioms six_sections_replay
end RR1296D3AllLabelLocalSix
