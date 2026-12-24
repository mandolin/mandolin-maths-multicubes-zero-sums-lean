import D5RayMoveOther
namespace D5RayOldB
open D5RayMove D5RayMoveOther
variable {K:Type*}[Field K]

/-- First ray supplies the old B-prime test: the actual second center
    keeps the original A denominator and Q4/A residue, no new target. -/
theorem old_B_ratio (Q:Fin 5→K)(a k:K)
    (hB:Q 0+Q 2=0)(hA:Q 1+Q 3≠0)(ha:a≠0):
    let W:=secondW Q a k
    W 0+W 2=0 ∧ W 1+W 3≠0 ∧ W 4/(W 1+W 3)=Q 4/(Q 1+Q 3):=by
  let W:=secondW Q a k
  have HU:W 0+W 2=0:=by
    have H:=(second_actual_UV Q a k).1
    try dsimp at H
    rw [show W 0+W 2=secondW Q a k 0+secondW Q a k 2 from rfl,H,hB,zero_mul]
  have HV:W 1+W 3=(Q 1+Q 3)*a^2:=by
    have H:=(second_actual_UV Q a k).2
    try dsimp at H
    change secondW Q a k 1+secondW Q a k 3=_
    rw [H,hB]
    ring
  have HZ:W 4=a^2*Q 4:=by
    simp [W,secondW,hB]
  refine ⟨HU,HV ▸ mul_ne_zero hA (pow_ne_zero _ ha),?_⟩
  change W 4/(W 1+W 3)=Q 4/(Q 1+Q 3)
  rw [HV,HZ,mul_comm (Q 1+Q 3),mul_div_mul_left _ _ (pow_ne_zero _ ha)]

/-- The actual D'-root local ratio equals −1, not just some square
    class; this is the direct input to the explicit cubic square. -/
theorem D_zero_ratio (Q:Fin 5→K)(a k:K)
    (hB:Q 0+Q 2≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)
    (hpair:a≠0∨k≠0)(hD:a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2=0):
    let W:=secondW Q a k
    W 0+W 2=0 ∧ W 1+W 3≠0 ∧ W 4/(W 1+W 3)= -1:=by
  obtain ⟨ha,hk,hJ⟩:=D5ActualLocalRay.second_pivot_units (Q 0+Q 2) (Q 1+Q 4) (Q 0-Q 2) (Q 1-Q 4) a k hB hv hK hpair hD
  let W:=secondW Q a k
  have HU:W 0+W 2=0:=by
    have H:=(second_actual_UV Q a k).1
    try dsimp at H
    change secondW Q a k 0+secondW Q a k 2=0
    rw [H,hD,mul_zero]
  have HV:W 1+W 3= -((Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*k)*(Q 0+Q 2)*k:=by
    simp [W,secondW,hD]
    ring
  have hn:W 1+W 3≠0:=by rw [HV];exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hJ) hB) hk
  have HZ:W 4= -(W 1+W 3):=(second_D_zero_actual Q a k hD).2.1
  refine ⟨HU,hn,?_⟩
  change W 4/(W 1+W 3)= -1
  rw [HZ,neg_div,div_self hn]
#print axioms old_B_ratio
#print axioms D_zero_ratio
end D5RayOldB
