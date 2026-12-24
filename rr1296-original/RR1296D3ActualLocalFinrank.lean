import RR1296D3ActualColumnLinear
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace RR1296D3ActualLocalFinrank
open Multicubes Matrix RR1296D2 RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3AllLabelLocalSix RR1296D3ActualColumnLinear RR1296D3ActiveCurvePoints
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def chartKernel (u i : K) (x y : Fin 4 → K) (b : RRLabel) :
    Submodule K (Fin (rrC b) → K) :=
  (rrChartMatrix u i x y b).mulVecLin.ker
noncomputable def localSubmodule (u i : K) (x y : Fin 4 → K) (b : RRLabel) :
    Submodule K (ActualAffine K) :=
  (chartKernel u i x y b).map (columnLinear b)
theorem mem_localSubmodule_iff (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (p : ActualAffine K) :
    p ∈ localSubmodule u i x y b ↔ poleBound (rrN b) p ∧ localCondition u i x y b hu p := by
  constructor
  · intro h
    obtain ⟨v,hv,hp⟩ := Submodule.mem_map.mp h
    change (rrChartMatrix u i x y b).mulVec v=0 at hv
    rw [columnLinear_eq] at hp
    rw [←hp]
    exact ⟨(actualColumnPoleSpaceEquiv b v).property,
      (actual_kernel_iff_local u i x y b hu hi hg hx0 hx1 v).mp hv⟩
  · rintro ⟨hp,hl⟩
    let q : {z : ActualAffine K // poleBound (rrN b) z} := ⟨p,hp⟩
    let v := (actualColumnPoleSpaceEquiv b).symm q
    have H : actualColumnPoleSpaceEquiv b v=q := Equiv.apply_symm_apply _ _
    apply Submodule.mem_map.mpr
    refine ⟨v,?_,?_⟩
    · change (rrChartMatrix u i x y b).mulVec v=0
      apply (actual_kernel_iff_local u i x y b hu hi hg hx0 hx1 v).mpr
      rw [H]
      exact hl
    · rw [columnLinear_eq,H]
noncomputable def kernelRecoverLinearEquiv (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
    chartKernel u i x y b ≃ₗ[K] (Fin 6 → K) where
  toEquiv := (rrLabelDetKernelEquiv b (rrChartMatrix u i x y b) hdet).symm
  map_add' v w := by
    change originalDetRecover (rrColumnCountSplit b) _ (v.val+w.val)=
      originalDetRecover (rrColumnCountSplit b) _ v.val+originalDetRecover (rrColumnCountSplit b) _ w.val
    funext j
    simp [originalDetRecover,detRecover,freeRead,fromOriginal,mul_add]
  map_smul' c v := by
    change originalDetRecover (rrColumnCountSplit b) _ (c • v.val)=
      c • originalDetRecover (rrColumnCountSplit b) _ v.val
    funext j
    simp [originalDetRecover,detRecover,freeRead,fromOriginal]
    ring
noncomputable def localLinearSixEquiv (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
    (Fin 6 → K) ≃ₗ[K] localSubmodule u i x y b :=
  (kernelRecoverLinearEquiv u i x y b hdet).symm.trans
    (Submodule.equivMapOfInjective (columnLinear b) (columnLinear_injective b) (chartKernel u i x y b))
theorem actual_local_finrank_six (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
    Module.finrank K (localSubmodule u i x y b)=6 := by
  rw [←LinearEquiv.finrank_eq (localLinearSixEquiv u i x y b hdet),Module.finrank_pi_fintype]
  simp
#print axioms mem_localSubmodule_iff
#print axioms localLinearSixEquiv
#print axioms actual_local_finrank_six
end RR1296D3ActualLocalFinrank

