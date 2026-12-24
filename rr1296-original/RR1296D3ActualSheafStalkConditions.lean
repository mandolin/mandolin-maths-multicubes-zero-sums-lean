import RR1296D3AllLabelActualStalk
import RR1296D3ActualSheafLocalLinearSix
namespace RR1296D3ActualSheafStalkConditions
open AlgebraicGeometry CategoryTheory Opposite Limits
open Multicubes RR1296D2 RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace RR1296D3ActualLocalFinrank
open RR1296D3ActualTwistedSheaf RR1296D3AllLabelLocalSix RR1296D3ActiveCurvePoints RR1296D3ActualMonomialBasis
open RR1296D3AllLabelFixedWitnesses RR1296D3AllLabelActualStalk RR1296D3ActualSheafLocalLinearSix RR1296D3ActualSheafGlobalMatching
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
theorem kernel_iff_stalk_fixed (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (v : Fin (rrColumnCount (rrN b)) → K) :
    (rrChartMatrix u i x y b).mulVec v=0 ↔
      allStalkConditions u i (fixedData u hu).a (fixedData u hu).a' x y b (actualColumnPoleSpaceEquiv b v).val := by
  let F := fixedData u hu
  exact all_label_stalk_iff u i F.a F.a' x y b v hu hi hg hx0 hx1
    F.Z F.W F.S F.S' F.hz F.hcZ F.hw F.hcW F.hs F.hs' F.hq F.hq' F.hne F.hcS F.hcS'
theorem pole_local_iff_stalk (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (p : {q : ActualAffine K // poleBound (rrN b) q}) :
    localCondition u i x y b hu p.val ↔ allStalkConditions u i (fixedData u hu).a (fixedData u hu).a' x y b p.val := by
  have H1 := actual_kernel_iff_local u i x y b hu hi hg hx0 hx1 ((actualColumnPoleSpaceEquiv b).symm p)
  have H2 := kernel_iff_stalk_fixed u i x y b hu hi hg hx0 hx1 ((actualColumnPoleSpaceEquiv b).symm p)
  rw [Equiv.apply_symm_apply] at H1 H2
  exact H1.symm.trans H2
theorem actual_global_section_iff_stalk (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (s : Γ(actualTwistedSheaf K (rrN b),⊤)) :
    s ∈ localSheafSubmodule u i x y b ↔
      allStalkConditions u i (fixedData u hu).a (fixedData u hu).a' x y b (actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b) s).val :=
  (mem_localSheaf_iff u i x y b hu hi hg hx0 hx1 s).trans
    (pole_local_iff_stalk u i x y b hu hi hg hx0 hx1 (actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b) s))
#print axioms kernel_iff_stalk_fixed
#print axioms actual_global_section_iff_stalk
end RR1296D3ActualSheafStalkConditions
