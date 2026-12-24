import RR1296D3ActualSheafGlobalLinear
import RR1296D3ActualSheafLocalSix
namespace RR1296D3ActualSheafLocalLinearSix
open AlgebraicGeometry CategoryTheory Opposite Limits
open Multicubes RR1296D2 RR1296D3ActualAffineNormalForm RR1296D3ActualLocalFinrank
open RR1296D3ActualMatchingLocalLinear RR1296D3ActualSheafGlobalLinear RR1296D3ActualSheafGlobalMatching
open RR1296D3ActualTwistedSheaf RR1296D3AllLabelLocalSix RR1296D3ActiveCurvePoints RR1296D3ActualMonomialBasis
open RR1296D3ActualChartGlobalTwist RR1296D3ActualGluedSectionUnique
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def sheafFirstLinear (n:Nat) : Γ(actualTwistedSheaf K n,⊤) →ₗ[K] ActualAffine K :=
  firstLinear.comp ((matchingSubmodule (K:=K) n).subtype.comp (actualSheafGlobalLinear K n).toLinearMap)
noncomputable def localSheafSubmodule (u i : K) (x y : Fin 4 → K) (b : RRLabel) :
    Submodule K Γ(actualTwistedSheaf K (rrN b),⊤) :=
  (localSubmodule u i x y b).comap (sheafFirstLinear (rrN b))
theorem sheafFirst_eq (n:Nat) (hn:4≤n) (s:Γ(actualTwistedSheaf K n,⊤)) :
    sheafFirstLinear n s=(actualSheafPoleEquiv K n hn s).val := by
  change (actualSheafMatchingEquiv K n s).val.1=_
  rfl
theorem mem_localSheaf_iff (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (s : Γ(actualTwistedSheaf K (rrN b),⊤)) :
    s ∈ localSheafSubmodule u i x y b ↔
    localCondition u i x y b hu (actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b) s).val := by
  change sheafFirstLinear (rrN b) s ∈ localSubmodule u i x y b ↔ _
  rw [sheafFirst_eq (rrN b) (actual_rrN_bound b),mem_localSubmodule_iff u i x y b hu hi hg hx0 hx1]
  simp [(actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b) s).property]
noncomputable def localSheafFirst (u i : K) (x y : Fin 4 → K) (b : RRLabel) :
 localSheafSubmodule u i x y b →ₗ[K] localSubmodule u i x y b where
  toFun s := ⟨sheafFirstLinear _ s.val,s.property⟩
  map_add' s t := by apply Subtype.ext; exact map_add (sheafFirstLinear _) _ _
  map_smul' c s := by apply Subtype.ext; exact map_smul (sheafFirstLinear _) _ _
theorem localSheafFirst_bijective (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) :
    Function.Bijective (localSheafFirst u i x y b) := by
  let E := RR1296D3ActualSheafLocalSix.actualSheafLocalEquiv u i x y b hu hi hg hx0 hx1
  let C : localSheafSubmodule u i x y b ≃
    {s : Γ(actualTwistedSheaf K (rrN b),⊤) //
      localCondition u i x y b hu ((actualSheafPoleEquiv K (rrN b) (actual_rrN_bound b)) s).val} :=
    Equiv.subtypeEquivRight (mem_localSheaf_iff u i x y b hu hi hg hx0 hx1)
  have H : (localSheafFirst u i x y b : localSheafSubmodule u i x y b → localSubmodule u i x y b) = (C.trans E : _ → _) := by
    funext s
    apply Subtype.ext
    exact sheafFirst_eq _ (actual_rrN_bound b) _
  rw [H]
  exact (C.trans E).bijective
noncomputable def localSheafLinearEquiv (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
 localSheafSubmodule u i x y b ≃ₗ[K] (Fin 6 → K) :=
  (LinearEquiv.ofBijective (localSheafFirst u i x y b) (localSheafFirst_bijective u i x y b hu hi hg hx0 hx1)).trans
    (localLinearSixEquiv u i x y b hdet).symm
theorem localSheaf_finrank_six (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
    Module.finrank K (localSheafSubmodule u i x y b)=6 := by
  rw [LinearEquiv.finrank_eq (localSheafLinearEquiv u i x y b hu hi hg hx0 hx1 hdet),Module.finrank_pi_fintype]
  simp
#print axioms localSheafLinearEquiv
#print axioms localSheaf_finrank_six
end RR1296D3ActualSheafLocalLinearSix
