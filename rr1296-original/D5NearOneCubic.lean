import D5OddCubicLocal
namespace D5NearOneCubic
open Polynomial D5ActualPadicNorm D5PadicResidue D5FiniteFreeAdic D5NormCoeffExact
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- Any actual integral cubic coefficient polynomial reducing identically
    to 1 is a unit square. No irreducibility or separability premise. -/
theorem polynomial_one_square (d:ZP)(g:Polynomial ZP)(h2:(2:ZMod p)≠0)
    (hg:g.map PadicInt.toZMod=1):
    ∃ a:AdjoinRoot (cubicP d),IsUnit a ∧ a^2=AdjoinRoot.mk (cubicP d) g:=by
  let f:=cubicP d
  have hm:f.Monic:=monic_X_pow_sub_C d (by decide)
  have h:∃ r:AdjoinRoot (f.map PadicInt.toZMod),IsUnit r∧
    r^2=reduceEquiv f (Ideal.Quotient.mk (J f) (AdjoinRoot.mk f g)):=by
    rw [reduceEquiv_mk,hg,map_one]
    exact ⟨1,isUnit_one,by simp⟩
  obtain ⟨a,ha,hu⟩:=padic_square_lift f hm (AdjoinRoot.mk f g) (quotient_two_unit f h2) h
  letI:=padic_adjoinRoot_henselian f hm
  letI:IsLocalHom (Ideal.Quotient.mk (J f)):=isLocalHom_of_le_jacobson_bot _ (HenselianRing.jac)
  exact ⟨a,hu.of_map (Ideal.Quotient.mk (J f)) a,ha⟩

theorem two_near_one_squares (d t:ZP)(ht:PadicInt.toZMod t=0)(h2:(2:ZMod p)≠0):
    ∃ a b:AdjoinRoot (cubicP d),IsUnit a ∧ IsUnit b∧
      a^2=1-AdjoinRoot.of (cubicP d) t*AdjoinRoot.root (cubicP d) ∧
      b^2=AdjoinRoot.of (cubicP d) (1-d*t^3):=by
  obtain ⟨a,ha,ha'⟩:=polynomial_one_square d (1-C t*X) h2 (by simp [ht])
  obtain ⟨b,hb,hb'⟩:=polynomial_one_square d (C (1-d*t^3)) h2 (by simp [ht])
  refine ⟨a,b,ha,hb,?_,?_⟩
  · simpa only [map_sub,map_one,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X] using ha'
  · simpa only [AdjoinRoot.mk_C] using hb'

#print axioms polynomial_one_square
#print axioms two_near_one_squares
end D5NearOneCubic

