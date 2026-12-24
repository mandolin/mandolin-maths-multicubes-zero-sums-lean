import RR1296D3ActualDivisorBlockEquiv
import RR1296D3TwistedActualChartCoefficients
namespace RR1296D3DegreeNineActualGlobalSections
open AlgebraicGeometry CategoryTheory Opposite
open Multicubes RR1296D2 RR1296D3ActualTwistedSheaf RR1296D3ActualSheafGlobalMatching RR1296D3ActualChartGlobalTwist
open RR1296D3ActualDegreeNineDivisor RR1296D3ActualDivisorBlockTable RR1296D3ActualDivisorBlockEquiv RR1296D3ActualBlockDivisorVanish
open RR1296D3ActualSheafLocalLinearSix RR1296D3ActualSheafStalkConditions RR1296D3TwistedActualChartCoefficients RR1296D3ActualMonomialBasis RR1296D3ActiveCurvePoints
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
def degreeNineSectionCondition (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (s : Γ(actualTwistedSheaf K (rrN b),⊤)) : Prop :=
  divisorStalkVanish (finiteGlobalEquiv K ((finiteProjection K (rrN b)).app ⊤ s))
    (infinityGlobalEquiv K ((infinityProjection K (rrN b)).app ⊤ s)) (actualEffectiveDivisor u i x y b hu hi hg)
theorem degreeNineSectionCondition_iff (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdis : actualDivisorBlocksDisjoint u i x y b hu hi hg) (s : Γ(actualTwistedSheaf K (rrN b),⊤)) :
    s ∈ localSheafSubmodule u i x y b ↔ degreeNineSectionCondition u i x y b hu hi hg s := by
  rw [actual_global_section_iff_stalk u i x y b hu hi hg hx0 hx1 s]
  rw [all_stalk_iff_effective_divisor u i x y b hu hi hg hdis]
  rw [actual_infinity_coefficient K (rrN b) (actual_rrN_bound b) s,actual_finite_coefficient K (rrN b) (actual_rrN_bound b) s]
  rfl
noncomputable def degreeNineSectionSubmodule (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdis : actualDivisorBlocksDisjoint u i x y b hu hi hg) : Submodule K Γ(actualTwistedSheaf K (rrN b),⊤) where
  carrier := {s | degreeNineSectionCondition u i x y b hu hi hg s}
  zero_mem' := (degreeNineSectionCondition_iff u i x y b hu hi hg hx0 hx1 hdis _).mp (Submodule.zero_mem _)
  add_mem' := fun ha hb => (degreeNineSectionCondition_iff u i x y b hu hi hg hx0 hx1 hdis _).mp (Submodule.add_mem _
    ((degreeNineSectionCondition_iff u i x y b hu hi hg hx0 hx1 hdis _).mpr ha)
    ((degreeNineSectionCondition_iff u i x y b hu hi hg hx0 hx1 hdis _).mpr hb))
  smul_mem' := fun c _ ha => (degreeNineSectionCondition_iff u i x y b hu hi hg hx0 hx1 hdis _).mp (Submodule.smul_mem _ c
    ((degreeNineSectionCondition_iff u i x y b hu hi hg hx0 hx1 hdis _).mpr ha))
theorem degreeNineSectionSubmodule_eq (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdis : actualDivisorBlocksDisjoint u i x y b hu hi hg) :
    degreeNineSectionSubmodule u i x y b hu hi hg hx0 hx1 hdis=localSheafSubmodule u i x y b := by
  ext s
  exact (degreeNineSectionCondition_iff u i x y b hu hi hg hx0 hx1 hdis s).symm
theorem degreeNineSection_finrank_six (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdis : actualDivisorBlocksDisjoint u i x y b hu hi hg)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
    Module.finrank K (degreeNineSectionSubmodule u i x y b hu hi hg hx0 hx1 hdis)=6 := by
  rw [degreeNineSectionSubmodule_eq,localSheaf_finrank_six u i x y b hu hi hg hx0 hx1 hdet]
#print axioms degreeNineSectionCondition_iff
#print axioms degreeNineSection_finrank_six
end RR1296D3DegreeNineActualGlobalSections
