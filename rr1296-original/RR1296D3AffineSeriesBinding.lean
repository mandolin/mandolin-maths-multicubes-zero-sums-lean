import RR1296D3AffinePointLocalSeries
namespace RR1296D3AffineSeriesBinding
open Polynomial RR1296D3AffinePointIdeal
variable {K : Type*} [Field K]
variable (p : Polynomial (Polynomial K)) (a c : K) (h : p.eval₂ (evalRingHom a) c = 0)
variable (φ : AdjoinRoot p →+* PowerSeries K)
theorem point_constant_compat (hC : ∀ k : K, φ (pointConst p k)=PowerSeries.C k)
    (hs : PowerSeries.constantCoeff (φ (pointS p))=a)
    (hz : PowerSeries.constantCoeff (φ (pointZ p))=c) :
    PowerSeries.constantCoeff.comp φ = pointEval p a c h := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro k
      change PowerSeries.constantCoeff (φ (pointConst p k)) = pointEval p a c h (pointConst p k)
      rw [hC,PowerSeries.constantCoeff_C,eval_const]
    · change PowerSeries.constantCoeff (φ (pointS p)) = pointEval p a c h (pointS p)
      rw [hs,eval_s]
  · change PowerSeries.constantCoeff (φ (pointZ p)) = pointEval p a c h (pointZ p)
    rw [hz,eval_z]
#print axioms point_constant_compat
end RR1296D3AffineSeriesBinding
