import D5RaySecondResidue
namespace D5RaySecondAvoid
open D5RayMove
variable {K:Type*}[Field K]
def finalU (Q:Fin 5→K):K:=Q 0+Q 2
def finalV (Q:Fin 5→K):K:=Q 1+Q 3
def finalNormGuard (Q:Fin 5→K):K:=(finalU Q)^3+(finalV Q)^3+4*(Q 4)^3

theorem second_geometric_good (Q:Fin 5→K)(a k:K)
    (hB:Q 0+Q 2≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)
    (hpair:a≠0∨k≠0)(hD:a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2=0)
    (h3:(3:K)≠0):
    let W:=secondW Q a k
    finalU W+finalV W≠0∧finalNormGuard W≠0:=by
  let W:=secondW Q a k
  obtain ⟨hU,hV,hZ⟩:=D5RayOldB.D_zero_ratio Q a k hB hv hK hpair hD
  have hZ':W 4= -finalV W:=by
    have H:W 4/finalV W= -1:=hZ
    have E:W 4=(-1:K)*finalV W:=(div_eq_iff hV).1 H
    simpa using E
  have HU:finalU W=0:=hU
  refine ⟨?_,?_⟩
  · rw [HU,zero_add];exact hV
  · change finalNormGuard W≠0;unfold finalNormGuard
    rw [HU,hZ',zero_pow (by decide:3≠0),zero_add]
    have E:(finalV W)^3+4*(-finalV W)^3= -3*(finalV W)^3:=by ring
    rw [E]
    exact mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero _ hV)
#print axioms second_geometric_good
end D5RaySecondAvoid
