import D5RayFirstAxisRoute
namespace D5RayOutsideFirst
open D5RayMove D5RayMoveOther D5RayFirstAxisRoute
variable {K:Type*}[Field K]

/-- The actual first secant output satisfies the cubic identically, not
    relying on geometric words. -/
theorem first_cubic (x y w l z a b:K)(hC:x^3+y^3+w^3+l^3+z^3=0):
    let Q:=firstQ x y w l z a b
    Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0:=by
  simp [firstQ,firstD,firstJ]
  linear_combination ((x+y)*a^2+(w+l)*b^2)^3*hC

/-- If D,G both units but A and first difference vanish, actual
    cubic yields the excluded discriminant zero. -/
theorem regular_first_good (x y w l z a b:K)
    (hC:x^3+y^3+w^3+l^3+z^3=0)(h2:(2:K)≠0)
    (hD:firstD x y w l a b≠0)
    (hB:firstQ x y w l z a b 0+firstQ x y w l z a b 2≠0)
    (hdisc:(x+y+w+l)^3+4*z^3≠0):
    Good (firstQ x y w l z a b):=by
  let Q:=firstQ x y w l z a b
  refine ⟨hB,?_⟩
  by_cases HA:Q 1+Q 3≠0
  · exact Or.inl HA
  by_cases HP:Q 0-Q 2≠0
  · exact Or.inr (Or.inl HP)
  exfalso
  push_neg at HA HP
  have Hpair:=first_pair_sum x y w l z a b
  have Hsum:Q 0+Q 2=firstD x y w l a b*(x+y+w+l):=by
    change Q 0+Q 2+(Q 1+Q 3)=_ at Hpair
    rw [HA,add_zero] at Hpair
    exact Hpair
  have HZ:Q 4=firstD x y w l a b*z:=by simp [Q,firstQ]
  have HC:=first_cubic x y w l z a b hC
  change Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0 at HC
  have E1:Q 2=Q 0:=(sub_eq_zero.mp HP).symm
  have E2:Q 3= -Q 1:=eq_neg_of_add_eq_zero_right HA
  rw [E1,E2,HZ] at HC
  rw [E1] at Hsum
  have E3:2*Q 0=firstD x y w l a b*(x+y+w+l):=by linear_combination Hsum
  have E3c:=congrArg (fun v:K=>v^3) E3
  have HH:(firstD x y w l a b)^3*((x+y+w+l)^3+4*z^3)=0:=by
    linear_combination 4*HC-E3c
  exact mul_ne_zero (pow_ne_zero _ hD) hdisc HH

/-- Full outside-S case D=0 gives both unit crossed pair sums. -/
theorem Dzero_good (x y w l z a b:K)
    (hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)
    (hpair:a≠0∨b≠0)(hD:firstD x y w l a b=0):
    Good (firstQ x y w l z a b):=by
  obtain ⟨hB,hA⟩:=first_D_zero_BA_units x y w l z a b hu hv hs hK hpair hD
  exact both_cross_good _ hB hA
#print axioms first_cubic
#print axioms regular_first_good
#print axioms Dzero_good
end D5RayOutsideFirst
