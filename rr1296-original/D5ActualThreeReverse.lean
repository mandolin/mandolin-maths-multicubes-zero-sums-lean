import D5FiveOpenSecantInverse
import D5RayInvolutions
import D5RaySecondInverse
namespace D5ActualThreeReverse
open D5FiveOpenSecant D5FiveOpenSecantInverse D5RayMove D5RayInvolutions D5RaySecondInverse
variable {K:Type*}[Field K]
def firstV (Q:Fin 5→K)(a b:K):Fin 5→K:=firstQ (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) a b
def d1 (Q:Fin 5→K)(a b:K):K:=firstD (Q 0) (Q 1) (Q 2) (Q 3) a b

/-- All three actual reverse secants retain the exact rational
    scale and original order. No final integer gcd reduction is
    asserted; this is the direction-surjectivity chain. -/
theorem reverse_chain (A P P0 Q W:Fin 5→K)(a b a2 k2 g0 g1 g2:K)
    (hA:cubic A=0)(hB:B A P≠0)(hg0:g0≠0)(hg1:g1≠0)(hg2:g2≠0)
    (hD1:d1 P0 a b≠0)(hQ:Q 0+Q 2≠0)
    (hD2:a2^2+(Q 1+Q 4)*(Q 0+Q 2)*k2^2≠0)
    (H0:∀ i,T A P i=g0*P0 i)
    (H1:∀ i,firstV P0 a b i=g1*Q i)
    (H2:∀ i,secondW Q a2 k2 i=g2*W i):
    let b2:=(Q 0+Q 2)*k2
    let s0:=(B A P)^3/g0^2
    let s1:=(d1 P0 a b)^3/g1^2
    let s2:=(D2 Q a2 b2)^3/((Q 0+Q 2)*g2)^2
    (s2^4*s1^2*s0≠0)∧T A (firstV (secondRaw W a2 b2) a b)=fun i=>(s2^4*s1^2*s0)*P i:=by
  let b2:=(Q 0+Q 2)*k2
  let s0:=(B A P)^3/g0^2
  let s1:=(d1 P0 a b)^3/g1^2
  let s2:=(D2 Q a2 b2)^3/((Q 0+Q 2)*g2)^2
  have D2E:D2 Q a2 b2=(Q 0+Q 2)*(a2^2+(Q 1+Q 4)*(Q 0+Q 2)*k2^2):=by simp [D2,b2];ring
  have hs0:s0≠0:=div_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hg0)
  have hs1:s1≠0:=div_ne_zero (pow_ne_zero _ hD1) (pow_ne_zero _ hg1)
  have hs2:s2≠0:=div_ne_zero (pow_ne_zero _ (by rw [D2E];exact mul_ne_zero hQ hD2)) (pow_ne_zero _ (mul_ne_zero hQ hg2))
  have F0:T A P0=fun i=>s0*P i:=actual_normalized_inverse A P P0 g0 hg0 hA H0
  have F1:firstV Q a b=fun i=>s1*P0 i:=by
    have H:=first_inverse_normalized (P0 0) (P0 1) (P0 2) (P0 3) (P0 4) a b g1 Q hg1 H1
    have E:(![P0 0,P0 1,P0 2,P0 3,P0 4]:Fin 5→K)=P0:=by funext i;fin_cases i <;> rfl
    change firstV Q a b=fun i=>s1*(![P0 0,P0 1,P0 2,P0 3,P0 4]:Fin 5→K) i at H
    rw [E] at H
    exact H
  have F2:secondRaw W a2 b2=fun i=>s2*Q i:=second_actual_inverse Q W a2 k2 g2 hg2 hQ H2
  have E1:firstV (secondRaw W a2 b2) a b=fun i=>s2^2*s1*P0 i:=by
    rw [F2]
    change firstQ (s2*Q 0) (s2*Q 1) (s2*Q 2) (s2*Q 3) (s2*Q 4) a b=_
    rw [first_homogeneous]
    have G:firstQ (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) a b=fun i=>s1*P0 i:=F1
    rw [G]
    funext i
    ring
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs2) (pow_ne_zero _ hs1)) hs0,?_⟩
  change T A (firstV (secondRaw W a2 b2) a b)=fun i=>(s2^4*s1^2*s0)*P i
  rw [E1,actual_homogeneous,F0]
  funext i
  ring
#print axioms reverse_chain
end D5ActualThreeReverse
