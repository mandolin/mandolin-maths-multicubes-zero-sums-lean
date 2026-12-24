import RR1296D3ActualSheafGlobalMatching
import RR1296D3ActualLocalFinrank
namespace RR1296D3ActualSheafLocalSix
open AlgebraicGeometry CategoryTheory Opposite Limits RR1296D3ActualTwistedSheaf RR1296D3ActualSheafGlobalMatching
open Multicubes RR1296D2 RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3AllLabelLocalSix RR1296D3ActualLocalFinrank RR1296D3ActiveCurvePoints RR1296D3ActualMonomialBasis
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def actualSheafLocalEquiv (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) :
    {s : Γ(actualTwistedSheaf K (rrN b),⊤) //
      localCondition u i x y b hu ((actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b)) s).val}
      ≃ localSubmodule u i x y b where
  toFun s := ⟨(actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b) s.val).val,
    (mem_localSubmodule_iff u i x y b hu hi hg hx0 hx1 _).mpr
      ⟨(actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b) s.val).property,s.property⟩⟩
  invFun p := ⟨(actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b)).symm
    ⟨p.val,((mem_localSubmodule_iff u i x y b hu hi hg hx0 hx1 _).mp p.property).1⟩,by
      rw [Equiv.apply_symm_apply]
      exact ((mem_localSubmodule_iff u i x y b hu hi hg hx0 hx1 _).mp p.property).2⟩
  left_inv s := by
    apply Subtype.ext
    apply (actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b)).injective
    rw [Equiv.apply_symm_apply]
  right_inv p := by
    apply Subtype.ext
    exact congrArg (fun v : {p : ActualAffine K // poleBound (rrN b) p} => v.val) (Equiv.apply_symm_apply (actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b)) ⟨p.val,((mem_localSubmodule_iff u i x y b hu hi hg hx0 hx1 _).mp p.property).1⟩)
noncomputable def actualSheafSixEquiv (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
    {s : Γ(actualTwistedSheaf K (rrN b),⊤) //
      localCondition u i x y b hu ((actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b)) s).val}
      ≃ (Fin 6 → K) :=
    (actualSheafLocalEquiv u i x y b hu hi hg hx0 hx1).trans
      (localLinearSixEquiv u i x y b hdet).symm.toEquiv
#print axioms actualSheafSixEquiv
end RR1296D3ActualSheafLocalSix


