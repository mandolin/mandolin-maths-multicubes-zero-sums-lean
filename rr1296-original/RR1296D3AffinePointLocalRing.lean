import RR1296D3AffinePointIdeal
import Mathlib.RingTheory.Localization.AtPrime.Basic
namespace RR1296D3AffinePointLocalRing
open Polynomial RR1296D3AffinePointIdeal
universe u
variable {K : Type u} [Field K]
variable (p : Polynomial (Polynomial K)) (a c : K) (h : p.eval₂ (evalRingHom a) c = 0)
noncomputable def pointPrime : Ideal (AdjoinRoot p) := RingHom.ker (pointEval p a c h)
instance : (pointPrime p a c h).IsPrime := RingHom.ker_isPrime (pointEval p a c h)
noncomputable abbrev PointLocal := Localization.AtPrime (pointPrime p a c h)
noncomputable def pointLocalEval : PointLocal p a c h →+* K :=
  IsLocalization.lift (M := (pointPrime p a c h).primeCompl) (g := pointEval p a c h) (by
    intro r
    apply isUnit_iff_ne_zero.mpr
    exact r.prop)
theorem local_eval_map (x : AdjoinRoot p) :
    pointLocalEval p a c h (algebraMap (AdjoinRoot p) (PointLocal p a c h) x) = pointEval p a c h x := by
  exact IsLocalization.lift_eq _ _
theorem maximalIdeal_generators :
    IsLocalRing.maximalIdeal (PointLocal p a c h) =
      Ideal.span {algebraMap (AdjoinRoot p) (PointLocal p a c h) (pointS p-pointConst p a),
                  algebraMap (AdjoinRoot p) (PointLocal p a c h) (pointZ p-pointConst p c)} := by
  rw [←IsLocalization.AtPrime.map_eq_maximalIdeal (pointPrime p a c h)]
  let f := algebraMap (AdjoinRoot p) (PointLocal p a c h)
  calc
    Ideal.map f (pointPrime p a c h) = Ideal.map f (pointIdeal p a c) :=
      congrArg (Ideal.map f) (pointIdeal_eq_ker p a c h).symm
    _ = Ideal.span {f (pointS p-pointConst p a),f (pointZ p-pointConst p c)} := by
      rw [pointIdeal, Ideal.map_span]
      congr 1
      ext x
      simp
      tauto
#print axioms local_eval_map
#print axioms maximalIdeal_generators
end RR1296D3AffinePointLocalRing
