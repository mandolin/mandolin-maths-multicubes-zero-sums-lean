import D5AtlasRawCommonFinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree
namespace D5AtlasRawSplitRoots
open Polynomial
variable {K:Type*}[Field K][IsAlgClosed K]
/-- Actual distinct cubic roots and the quadratic splitting root,
    existence in any algebraically closed field of char not 3. -/
theorem split_roots (d A:K)(hd:d≠0)(hA:A≠0)(h3:(3:K)≠0):
    ∃ j r s t:K,j^2= -A∧j≠0∧r^3=d∧s^3=d∧t^3=d∧
      r+s+t=0∧r*s+r*t+s*t=0∧s-r≠0∧t-r≠0∧t-s≠0:=by
  obtain ⟨j,hj⟩:=IsAlgClosed.exists_pow_nat_eq (-A) (n:=2) (by decide)
  have hj0:j≠0:=fun E=>hA (by simpa [E] using hj.symm)
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq d (n:=3) (by decide)
  have hr0:r≠0:=fun E=>hd (by simpa [E] using hr.symm)
  have hdeg:(X^2+X+1:K[X]).degree=2:=by compute_degree!
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_root (X^2+X+1:K[X]) (by rw [hdeg];decide)
  have hz':z^2+z+1=0:=by simpa [IsRoot] using hz
  have hz0:z≠0:=fun E=>by simp [E] at hz'
  have hz1:z≠1:=fun E=>h3 (by rw [E] at hz';linear_combination hz')
  have hz3:z^3=1:=by linear_combination (z-1)*hz'
  have hzz:z^2≠z:=by
    intro E
    have H:z*(z-1)=0:=by linear_combination E
    exact mul_ne_zero hz0 (sub_ne_zero.mpr hz1) H
  have hz21:z^2≠1:=by
    intro E
    have H:z=1:=by linear_combination hz3-z*E
    exact hz1 H
  refine ⟨j,r,r*z,r*z^2,hj,hj0,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_pow,hr,hz3,mul_one]
  · rw [mul_pow,hr,←pow_mul];change d*z^6=d; rw [show z^6=(z^3)^2 by ring,hz3,one_pow,mul_one]
  · linear_combination r*hz'
  · have H:z+z^2+z^3=0:=by linear_combination z*hz'
    linear_combination r^2*H
  · intro E
    have H:r*(z-1)=0:=by linear_combination E
    exact mul_ne_zero hr0 (sub_ne_zero.mpr hz1) H
  · intro E
    have H:r*(z^2-1)=0:=by linear_combination E
    exact mul_ne_zero hr0 (sub_ne_zero.mpr hz21) H
  · intro E
    have H:r*(z^2-z)=0:=by linear_combination E
    exact mul_ne_zero hr0 (sub_ne_zero.mpr hzz) H
#print axioms split_roots
end D5AtlasRawSplitRoots

