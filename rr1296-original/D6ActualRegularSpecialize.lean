import D6ActualResidualDeformed
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [Infinite K]
noncomputable def cubicForFact (R : K) (f : Fact K) : K[X] :=
  X^3-C f.c*X^2+C (R*f.B)*X-C (R*f.a)
def shiftedCombinedFact (R t : K) (f : Fact K) : Fact K :=
  ⟨f.c,R*f.B,R*f.a-t,f.d⟩
theorem deformedFact_at (R t : K) (f : Fact K) :
    mapFact (evalRingHom t) (deformedFact R f)=shiftedCombinedFact R t f := by
  simp [mapFact,deformedFact,shiftedCombinedFact]
theorem actualResidualT_eval (R t : K) (fs : Fin 4→Fact K) (j : Fin 4) (m n o p i : Nat) :
    (actualResidualT R fs j m n o p i).eval t =
      let F := fun k=>shiftedCombinedFact R t (fs k)
      prodResidual (physicalExtraShift 1 F (shAt j m)) (physicalExtraShift 1 F (shAt j n))
        (physicalExtraShift 1 F (shAt j o)) (physicalExtraShift 1 F (shAt j p))
        (fun i=>tot 1 (newtonReg 1 (trace4 1 F) i)) i := by
  let l := evalRingHom t
  let invN := fun n : Nat=>C ((n:K)⁻¹)
  let polys := fun j=>deformedFact R (fs j)
  let F := fun k=>shiftedCombinedFact R t (fs k)
  have hl : l ∘ invN = fun n:Nat=>(n:K)⁻¹ := by funext n; simp [l,invN]
  have hE : l ∘ plainE invN 1 polys = fun i=>tot 1 (newtonReg 1 (trace4 1 F) i) := by
    funext i
    change l (plainE invN 1 polys i) = _
    rw [plainE_map,hl]
    simpa [l,polys,F,plainE,deformedFact_at] using
      ringNewton_matches 1 (trace4 1 F) i
  have hW (q : Nat) : l ∘ plainW invN 1 polys (shAt j q)=physicalExtraShift 1 F (shAt j q) := by
    funext n
    change l (plainW invN 1 polys (shAt j q) n) = _
    rw [plainW_map,hl]
    simp [l,polys,F,plainW,plainE,deformedFact_at,physicalExtraShift,ringNewton_matches]
  change l (prodResidual _ _ _ _ _ _) = _
  rw [prodResidual_map,hW,hW,hW,hW,hE]
theorem actualResidual_zero_of_regular (R : K) (fs : Fin 4→Fact K) (j : Fin 4) (m n o p i : Nat)
    (h : ∀ t : K, (∀ k, t ∉ badConstantShifts (cubicForFact R (fs k))) →
      let F := fun k=>shiftedCombinedFact R t (fs k)
      prodResidual (physicalExtraShift 1 F (shAt j m)) (physicalExtraShift 1 F (shAt j n))
        (physicalExtraShift 1 F (shAt j o)) (physicalExtraShift 1 F (shAt j p))
        (fun i=>tot 1 (newtonReg 1 (trace4 1 F) i)) i=0) :
    prodResidual (physicalExtraShift R fs (shAt j m)) (physicalExtraShift R fs (shAt j n))
       (physicalExtraShift R fs (shAt j o)) (physicalExtraShift R fs (shAt j p))
       (fun i=>tot R (newtonReg R (trace4 R fs) i)) i = 0 := by
  have hp : actualResidualT R fs j m n o p i=0 := by
    apply four_shift_polynomial_zero (fun k=>cubicForFact R (fs k))
    intro t ht
    rw [actualResidualT_eval]
    exact h t ht
  rw [←actualResidualT_eval_zero,hp,eval_zero]
#print axioms actualResidual_zero_of_regular
end D6ActualJbase

