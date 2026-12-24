import D5AtlasRawSameDeltaSeven
import D5AtlasRawMUnit
namespace D5AtlasRawSameDeltaNorm
open D5AtlasRawSameDeltaSeven D5AtlasRawPhysicalGuardScales D5AtlasRawClearBinding D5AtlasRawIntegralPolys
open D5AtlasRawGuardFamily D5AtlasRawPhaseNumerators D5AtlasRawSevenCoprime D5AtlasRawFiveCoprime
open D5PhaseReplay D5ActualGuard D5SixNormLaws D5PhasePolynomial D5SixNormBridge D5OuterPrecisionRecover D5PhaseVectorReplay D5NormalizedPhase QuadraticAlgebra
theorem physical_m_unit (d A V:ℤ)(hV:V≠0)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))
    (R:ℕ)(hR:0<R)(x:Fin 6→ℤ)(z:Fin 8→ℤ)
    (hz:∀ i,(z i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x) i)
    (hm:origM A z≠0):IsUnit (mkSix (d:ℚ) (A:ℚ) (fun i=>(x i:ℚ))):=by
  apply D5AtlasRawMUnit.m_unit (d:ℚ) (A:ℚ) eta0
  intro E
  have H:=decode_scales d A V hV w0 eta0 R hR x z hz
  have hEq:(MvPolynomial.eval x (mP d A (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)):ℚ)=0:=by
    rw [eval_clear,eval_m,clear_eta,D5AtlasRawScalePhase.norm_scale]
    change (etaDen (A:ℚ) eta0:ℚ)^2*QuadraticAlgebra.norm (lambdaPoly (d:ℚ) (A:ℚ) eta0 (fun i=>(x i:ℚ)))=0
    rw [E,mul_zero]
  have hZ:MvPolynomial.eval x (mP d A (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0))=0:=by exact_mod_cast hEq
  have H0:=H.1
  rw [hZ] at H0
  have hRz:(R:ℤ)≠0:=by exact_mod_cast (Nat.ne_of_gt hR)
  have he:(etaDen (A:ℚ) eta0:ℤ)≠0:=by exact_mod_cast (Nat.ne_of_gt (D5AtlasRawClearCoeffs.denPos (![eta0.re,eta0.im]:Fin 2→ℚ)))
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero he hRz)) hm H0.symm
/-- On precisely the SAME delta selected by the three guard lists:
the original normalized coordinates satisfy both source norm identities.
This never chooses a new x or modifies z. -/
theorem physical_norms (d A V:ℤ)(hV:V≠0)(w0:Tri (A:ℚ))(eta0 H0:Q (A:ℚ))
    (he:IsUnit eta0)(hphase:triNorm (d:ℚ) (A:ℚ) w0*star eta0=H0*eta0)
    (R:ℕ)(hR:0<R)(x:Fin 6→ℤ)(z:Fin 8→ℤ)
    (hz:∀ i,(z i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x) i)
    (hm:origM A z≠0):
    ∃ W:Tri (A:ℚ),∃ l:Q (A:ℚ),
      D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x=targetVec (A:ℚ) W l∧
      (∀ i,(z i:ℚ)=decodeQ (V:ℚ) (targetVec (A:ℚ) W l) i)∧
      mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) W)*star (mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) W))=
        (scalar (d:ℚ) (A:ℚ) l*star (scalar (d:ℚ) (A:ℚ) l))*
        (mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) w0)*star (mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) w0)))∧
      sixNorm (d:ℚ) (A:ℚ) (mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) W))=(l*star l)*l*H0:=by
  obtain ⟨W,l,H,HW,HN⟩:=normalized_global_exact (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 H0 he hphase x
    (physical_m_unit d A V hV w0 eta0 R hR x z hz hm)
  refine ⟨W,l,H,?_,HW,HN⟩
  intro i
  rw [←H]
  exact hz i
#print axioms physical_m_unit
#print axioms physical_norms
end D5AtlasRawSameDeltaNorm




