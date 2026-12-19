import Multicubes.RR1296QuotientRing
namespace Multicubes
theorem rrClearedPivot_det {K : Type*} [CommRing K] {n : ℕ}
    (g : RRIntegralRing →+* K) (hg : Function.Injective g)
    (A : Matrix (Fin n) (Fin n) RRIntegralRing)
    (T : Matrix (Fin n) (Fin n) K) (d : K)
    (hc : g.mapMatrix A = d • T)
    (M B : Matrix (Fin n) (Fin n) RRField)
    (he : ∀ i j, rrQuotientEval (A i j) = M i j)
    (h : rrInverseCheck M B = true) : T.det ≠ 0 := by
  have ha := rrQuotientPivot_det A M B he h
  have hn : g A.det ≠ 0 := by
    intro hz
    apply ha
    apply hg
    simpa using hz
  intro hz
  apply hn
  rw [g.map_det, hc, Matrix.det_smul, hz, mul_zero]
end Multicubes
