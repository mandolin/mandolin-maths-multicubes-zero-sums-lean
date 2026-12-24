import D5SplitFull
import D5PadicD2FullPhase
namespace D5PadicSplitUnits
open D5SplitPhase
variable {p:ℕ}[Fact p.Prime]

theorem unit_of_residue_ne_zero (x:ℤ_[p])(hx:PadicInt.toZMod x≠0):IsUnit x:=by
  by_contra H
  apply hx
  change x∈RingHom.ker PadicInt.toZMod
  rw [PadicInt.ker_toZMod]
  exact (IsLocalRing.mem_maximalIdeal x).mpr H

/-- Lift one residue avoiding the explicit six bad roots; the same l
    supplies all three true p-adic units for the split branch. -/
theorem padic_split_scalar_choice (d Z:ℤ_[p])(hp:6<p):
    ∃ l:ℤ_[p],IsUnit l ∧ IsUnit (1+d^2*l^3) ∧ IsUnit (Z*d*l^2-1):=by
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  have hcard:6<Fintype.card (ZMod p):=by rw [ZMod.card];exact hp
  obtain ⟨l₀,hl₀,hD,hL⟩:=split_l_choice (bar d) (bar Z) hcard
  obtain ⟨l,hl⟩:=ZMod.ringHom_surjective bar l₀
  refine ⟨l,unit_of_residue_ne_zero l (by change bar l≠0; rw [hl]; exact hl₀),?_,?_⟩
  · apply unit_of_residue_ne_zero
    change bar (1+d^2*l^3)≠0
    simpa only [map_add,map_mul,map_pow,map_one,hl] using hD
  · apply unit_of_residue_ne_zero
    change bar (Z*d*l^2-1)≠0
    simp only [map_sub,map_mul,map_pow,map_one,hl]
    exact hL

/-- Every explicit denominator used by the actual split f,g and
    lambda has a unit in the p-adic integers. -/
theorem padic_split_denominators (V j c X Y D:ℤ_[p])
    (h2:(2:ZMod p)≠0)(hV:IsUnit V)(hj:IsUnit j)(hc:IsUnit c)
    (hH:IsUnit (V*Y+j*X))(hD:IsUnit D):
    IsUnit (2*V) ∧ IsUnit (2*j) ∧ IsUnit (c*V*(V*Y+j*X)) ∧ IsUnit D ∧ IsUnit (2:ℤ_[p]):=by
  have H2:IsUnit (2:ℤ_[p]):=unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h2)
  exact ⟨H2.mul hV,H2.mul hj,(hc.mul hV).mul hH,hD,H2⟩

/-- At d0 or D1 the prescribed signed square root can be kept to the
    entire original prime power while lifting to an actual split root. -/
theorem padic_split_root_deep (U V j₀:ℤ_[p])(n:ℕ)(hn:n≠0)
    (h0:j₀^2+U*V∈(IsLocalRing.maximalIdeal ℤ_[p])^n)
    (h2:(2:ZMod p)≠0)(hju:PadicInt.toZMod j₀≠0):
    ∃ j:ℤ_[p],j^2= -U*V ∧ IsUnit j ∧
      j-j₀∈(IsLocalRing.maximalIdeal ℤ_[p])^n:=by
  let I:=IsLocalRing.maximalIdeal ℤ_[p]
  have H2:IsUnit (2:ℤ_[p]):=unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h2)
  have H0:j₀^2-(-U*V)∈I^n:=by
    simpa only [neg_mul,sub_neg_eq_add] using h0
  have Hju:IsUnit j₀:=unit_of_residue_ne_zero _ hju
  letI:HenselianRing ℤ_[p] I:=inferInstance
  obtain ⟨j,hj,hcong⟩:=D5HenselDeep.square_lift_deep I n hn (-U*V) j₀ H0
    (H2.map (Ideal.Quotient.mk I)) (Hju.map (Ideal.Quotient.mk I))
  have HJ:PadicInt.toZMod j=PadicInt.toZMod j₀:=
    D5PadicD2FullPhase.deep_to_residue n hn j j₀ (Ideal.Quotient.eq.mpr hcong)
  exact ⟨j,hj,unit_of_residue_ne_zero _ (by rw [HJ];exact hju),hcong⟩

#print axioms padic_split_root_deep
#print axioms unit_of_residue_ne_zero
#print axioms padic_split_scalar_choice
#print axioms padic_split_denominators
end D5PadicSplitUnits
