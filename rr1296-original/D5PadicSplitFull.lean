import D5SplitIntegralFull
namespace D5PadicSplitFull
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility D5PadicSplitUnits
open D5SplitIntegralFull
variable {p:ℕ}[Fact p.Prime]

/-- Full §4(ii) branch at a true split root with H+ a unit.
    All eight output coefficients are integral, m=1 and Delta mod p
    is nonzero, with the actual original target conic and norm. -/
theorem padic_split_full_phase (d U V c Z X Y j:ℤ_[p])
    (hp:6<p)(h2:(2:ZMod p)≠0)(hV:IsUnit V)(hj:j^2= -U*V)(hjU:IsUnit j)(hc:IsUnit c)
    (hH:IsUnit (V*Y+j*X))(hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H:ℤ_[p],T^2+U*V*H^2=1 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*V) 0
      N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨T,H⟩ :=by
  obtain ⟨l,hl,hD,hL⟩:=padic_split_scalar_choice d Z hp
  have H2:IsUnit (2:ℤ_[p]):=unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h2)
  obtain ⟨r,a,e,g,b,s,T,H,hm,hDel,hW,hN⟩:=split_integral_full
    (PadicInt.Coe.ringHom (p:=p)) Subtype.coe_injective d U V c Z X Y j l H2 hV hj hjU hc hH hD hl hL hC
  exact ⟨r,a,e,g,b,s,T,H,hm,isUnit_iff_ne_zero.mp (hDel.map PadicInt.toZMod),hW,hN⟩

/-- For the actual d0,D1 prescribed j-root, one and the same full
    exponent witness supplies the split phase and H+ unit. -/
theorem padic_split_precise_phase (d U V c Z X Y j₀:ℤ_[p])(n:ℕ)(hn:n≠0)
    (hp:6<p)(h2:(2:ZMod p)≠0)(hV:IsUnit V)(hc:IsUnit c)
    (h0:j₀^2+U*V∈(IsLocalRing.maximalIdeal ℤ_[p])^n)
    (hju:PadicInt.toZMod j₀≠0)(hH:PadicInt.toZMod (V*Y+j₀*X)≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ j r a e g b s T H:ℤ_[p],j^2= -U*V ∧
      j-j₀∈(IsLocalRing.maximalIdeal ℤ_[p])^n ∧
      T^2+U*V*H^2=1 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*V) 0
      N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨T,H⟩:=by
  obtain ⟨j,hj,hjU,hcong⟩:=padic_split_root_deep U V j₀ n hn h0 h2 hju
  have hbar:=D5PadicD2FullPhase.deep_to_residue n hn j j₀ (Ideal.Quotient.eq.mpr hcong)
  have HH:IsUnit (V*Y+j*X):=by
    apply unit_of_residue_ne_zero
    simp only [map_add,map_mul,hbar] at hH ⊢
    exact hH
  obtain ⟨r,a,e,g,b,s,T,H,hm,hdel,hW,hN⟩:=padic_split_full_phase d U V c Z X Y j hp h2 hV hj hjU hc HH hC
  exact ⟨j,r,a,e,g,b,s,T,H,hj,hcong,hm,hdel,hW,hN⟩

#print axioms padic_split_full_phase
#print axioms padic_split_precise_phase
end D5PadicSplitFull
