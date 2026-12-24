import D5CubicSplitBridge
namespace D5PadicSplitNonunitFull
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility
open D5CubicLinearSplit D5PadicSplitUnits D5CubicSplitBridge
variable {p:ℕ}[Fact p.Prime]

/-- Actual original α at the one bad residue root, not chosen separately
    for any subsequent norm phases. -/
theorem padic_bad_root (d Z:ℤ_[p])(hd:PadicInt.toZMod d≠0)(h3:(3:ZMod p)≠0)
    (hB:(PadicInt.toZMod Z)^3=PadicInt.toZMod d):
    ∃ α:ℤ_[p], α^3=d ∧ PadicInt.toZMod α=PadicInt.toZMod Z ∧
      IsUnit (3*α^2) ∧ IsUnit (Z^2+α*Z+α^2):=by
  let I:=IsLocalRing.maximalIdeal ℤ_[p]
  let e:=D5PadicResidue.resE (p:=p)
  have hZ:PadicInt.toZMod Z≠0:=by intro H;rw [H,zero_pow (by decide)] at hB;exact hd hB.symm
  have h0:Ideal.Quotient.mk I (Z^3)=Ideal.Quotient.mk I d:=by
    apply e.injective
    rw [map_pow,map_pow]
    exact hB
  have h3':IsUnit (Ideal.Quotient.mk I (3:ℤ_[p])):=
    (unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h3)).map (Ideal.Quotient.mk I)
  have hU':IsUnit (Ideal.Quotient.mk I Z):=(unit_of_residue_ne_zero _ hZ).map (Ideal.Quotient.mk I)
  obtain ⟨α,hα,hαZ⟩:=cubic_root_lift I d Z h0 h3' hU'
  have hr:PadicInt.toZMod α=PadicInt.toZMod Z:=by
    exact congrArg e hαZ
  refine ⟨α,hα,hr,?_,?_⟩
  · apply unit_of_residue_ne_zero
    simp only [map_mul,map_pow,map_ofNat,hr]
    exact mul_ne_zero h3 (pow_ne_zero _ hZ)
  · apply unit_of_residue_ne_zero
    simp only [map_add,map_mul,map_pow,hr]
    have HH:(PadicInt.toZMod Z)^2+PadicInt.toZMod Z*PadicInt.toZMod Z+(PadicInt.toZMod Z)^2=3*(PadicInt.toZMod Z)^2:=by ring
    rw [HH]
    exact mul_ne_zero h3 (pow_ne_zero _ hZ)

/-- Entire split β-nonunit branch with H+ residue zero. Exact original
    W, same lifted α, original θ³=d, m=1, Δ true unit. -/
theorem padic_split_nonunit_full (d U V c Z X Y j:ℤ_[p])
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hV:IsUnit V)(hc:IsUnit c)
    (hd:PadicInt.toZMod d≠0)(hj:j^2= -U*V)(hjU:IsUnit j)
    (hB:(PadicInt.toZMod Z)^3=PadicInt.toZMod d)
    (hH:PadicInt.toZMod (V*Y+j*X)=0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s t h:ℤ_[p],t^2+U*V*h^2=1 ∧ IsUnit (e*b-s*a) ∧
      AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*V) 0
      N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩=
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨t,h⟩:=by
  obtain ⟨α,hα,_,h3α,hQ⟩:=padic_bad_root d Z hd h3 hB
  have h2':IsUnit (2:ℤ_[p]):=unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h2)
  have hHp:IsUnit (V*Y+j*X-1):=by apply unit_of_residue_ne_zero;rw [map_sub,hH,map_one,zero_sub];exact neg_ne_zero.mpr one_ne_zero
  subst d
  exact split_nonunit_bridge α U V c Z X Y j h2' hV hc hjU hj h3α hQ hHp hC

#print axioms padic_bad_root
#print axioms padic_split_nonunit_full
end D5PadicSplitNonunitFull
