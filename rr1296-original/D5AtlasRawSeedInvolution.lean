import D5AtlasRawUniformS0
import D5AtlasRawSeedOpen
namespace D5AtlasRawSeedInvolution
open D5AtlasRawInitialActual D5AtlasRawAxes D5AtlasRawGuardGrid D5AtlasRawSeedOpen
variable {K:Type*}[Field K][CharZero K]
/-- Exact secant map algebraic involution, not just a dominant
rational map asserted by dimension. -/
theorem polar_sec_d (A P:Fin 5→K)(hP:cube P=0):
    polar (secant A P) P= -(polar A P)*(polar P A)^2:=by
  have E(d q:K):polar (fun i=>d*P i-q*A i) P=d^2*cube P-2*d*q*polar P A+q^2*polar A P:=by
    unfold polar cube;ring
  unfold secant
  rw [E,hP]
  ring
theorem polar_sec_q (A P:Fin 5→K)(hP:cube P=0):
    polar P (secant A P)= -(polar P A)^2:=by
  have E(d q:K):polar P (fun i=>d*P i-q*A i)=d*cube P-q*polar P A:=by unfold polar cube;ring
  unfold secant
  rw [E,hP];ring
theorem secant_twice (A P:Fin 5→K)(hP:cube P=0):
    secant (secant A P) P=fun i=> -(polar P A)^3*A i:=by
  funext i
  change polar (secant A P) P*P i-polar P (secant A P)*secant A P i=_
  rw [polar_sec_d A P hP,polar_sec_q A P hP]
  unfold secant
  ring
/-- The entire p0 guard list has an explicit common point over any
algebraically closed char0 field (z³=-100), independent of P. -/
theorem post_open_point [IsAlgClosed K]:
    ∃ Q:Fin 5→K,cube Q=0∧
      let u:=Q 0+Q 1
      let v:=Q 2+Q 3
      u≠0∧v≠0∧u+v≠0∧u*(Q 0-Q 1)^2+v*(Q 2-Q 3)^2≠0∧
      Q 1+Q 2≠0∧(u+v)^3+4*Q 4^3≠0∧Q 4≠0:=by
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq (-(100:K)) (n:=3) (by decide)
  have h0:z≠0:=by intro E;rw [E,zero_pow (by decide:3≠0)] at hz;norm_num at hz
  refine ⟨![1,2,3,4,z],?_,?_⟩
  · simp [cube,hz];norm_num
  · simp [hz,h0];norm_num
/-- Nonzero discriminant and nonzero q,d hold on the involutive
open locus. The pointwise guardPoly nonzero on every nonzero P
also requires the usual geometric irreducibility/open-intersection
argument, documented separately; do not assert it by this lemma. -/
theorem secant_open_inverse (A P:Fin 5→K)(hP:cube P=0)
    (hd:polar A P≠0)(hq:polar P A≠0):
    polar (secant A P) P≠0∧polar P (secant A P)≠0∧
      secant (secant A P) P=fun i=> -(polar P A)^3*A i:=by
  refine ⟨?_,?_,secant_twice A P hP⟩
  · rw [polar_sec_d A P hP];exact mul_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ hq)
  · rw [polar_sec_q A P hP];exact neg_ne_zero.mpr (pow_ne_zero _ hq)
#print axioms polar_sec_d
#print axioms polar_sec_q
#print axioms secant_twice
#print axioms post_open_point
#print axioms secant_open_inverse
end D5AtlasRawSeedInvolution


