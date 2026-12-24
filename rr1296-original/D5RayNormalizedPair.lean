import D5RayFirstAllLocal
import Mathlib.Data.Int.GCD
namespace D5RayNormalizedPair
open D5PadicSplitUnits

/-- Actual common gcd extraction from original nonzero pair sums.
    Coefficients guarantee at least one unit at every p. -/
theorem pair_gcd (u v:ℤ)(hu:u≠0):
    ∃ g U V a b:ℤ,g≠0∧u=g*U∧v=g*V∧a*U+b*V=1:=by
  let g:ℤ:=Int.gcd u v
  have hg:g≠0:=by
    intro E
    have H:=Int.gcd_dvd_left u v
    change g∣u at H
    rw [E,zero_dvd_iff] at H
    exact hu H
  obtain ⟨U,hU⟩:=Int.gcd_dvd_left u v
  obtain ⟨V,hV⟩:=Int.gcd_dvd_right u v
  change u=g*U at hU
  change v=g*V at hV
  let a:=Int.gcdA u v
  let b:=Int.gcdB u v
  have H:=Int.gcd_eq_gcd_ab u v
  change g=u*a+v*b at H
  rw [hU,hV] at H
  refine ⟨g,U,V,a,b,hg,hU,hV,?_⟩
  apply mul_left_cancel₀ hg
  linear_combination -H

theorem units_from_bezout (p:ℕ)[Fact p.Prime](U V a b:ℤ)(h:a*U+b*V=1):
    IsUnit (U:ℤ_[p])∨IsUnit (V:ℤ_[p]):=by
  by_cases H:PadicInt.toZMod (U:ℤ_[p])=0
  · right
    apply unit_of_residue_ne_zero
    intro H'
    let e:ℤ→+*ZMod p:=PadicInt.toZMod.comp (Int.castRingHom ℤ_[p])
    have E:=congrArg e h
    rw [map_add,map_mul,map_mul,map_one] at E
    change e a*PadicInt.toZMod (U:ℤ_[p])+e b*PadicInt.toZMod (V:ℤ_[p])=1 at E
    rw [H,H',mul_zero,mul_zero,zero_add] at E
    exact zero_ne_one E
  · exact Or.inl (unit_of_residue_ne_zero _ H)
#print axioms pair_gcd
#print axioms units_from_bezout
end D5RayNormalizedPair
