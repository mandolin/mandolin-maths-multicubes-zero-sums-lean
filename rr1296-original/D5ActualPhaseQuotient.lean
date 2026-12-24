import D5ActualPhase
namespace D5ActualPhaseQuotient
open Polynomial D5ActualPhase D5NormCoeffExact
variable {R:Type*}[CommRing R]

/-- The first actual post-phase norm equation is an equality in the
    same original cubic quotient, with no free extra scaling. -/
theorem actual_phase_norm_in_quotient (d U V c Z T H sigma r a e g b s:R)
    (hs:sigma^2=1)
    (hW:AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))):
    AdjoinRoot.of (cubicP d) V*
      (AdjoinRoot.mk (cubicP d) (quad (sigma*(T*r-U*H*g)) (sigma*(T*a-U*H*b)) (sigma*(T*e-U*H*s))))^2+
    AdjoinRoot.of (cubicP d) U*
      (AdjoinRoot.mk (cubicP d) (quad (sigma*(T*g+V*H*r)) (sigma*(T*b+V*H*a)) (sigma*(T*s+V*H*e))))^2=
    AdjoinRoot.of (cubicP d) (c*(T^2+U*V*H^2))*
      (AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) :=by
  let p:=cubicP d
  let of:=AdjoinRoot.of p
  let A:=AdjoinRoot.mk p (quad r a e)
  let B:=AdjoinRoot.mk p (quad g b s)
  have Hf1:AdjoinRoot.mk p (quad (sigma*(T*r-U*H*g)) (sigma*(T*a-U*H*b)) (sigma*(T*e-U*H*s))) =
      of sigma*(of T*A-of U*of H*B):=by
    dsimp [A,B,of]
    simp only [quad,map_add,map_mul,map_sub,map_pow,AdjoinRoot.mk_C]
    ring
  have Hg1:AdjoinRoot.mk p (quad (sigma*(T*g+V*H*r)) (sigma*(T*b+V*H*a)) (sigma*(T*s+V*H*e))) =
      of sigma*(of T*B+of V*of H*A):=by
    dsimp [A,B,of]
    simp only [quad,map_add,map_mul,map_pow,AdjoinRoot.mk_C]
    ring
  have HS:(of sigma)^2=1:=by rw [←map_pow,hs,map_one]
  change of V*(AdjoinRoot.mk p (quad _ _ _))^2+
    of U*(AdjoinRoot.mk p (quad _ _ _))^2=_
  rw [Hf1,Hg1]
  rw [actual_phase_norm_pair (of U) (of V) (of T) (of H) A B (of sigma) HS,hW]
  simp only [map_mul,map_add,map_pow]
  ring

#print axioms actual_phase_norm_in_quotient
end D5ActualPhaseQuotient
