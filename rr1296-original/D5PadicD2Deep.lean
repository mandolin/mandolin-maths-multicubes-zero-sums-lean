import D5D2DeepCoeffs
namespace D5PadicD2Deep
open Polynomial D5NormCoeffExact D5NormDivisibility D5D2ExactResidue D5D2DeepApprox
open D5D2DeepCoeffs D5ActualPadicNorm D5PadicResidue D5HenselDeep D5ActualNormDelta
variable {p:ℕ}[Fact p.Prime]

/-- Actual D2' p-adic root lift preserving all prescribed coefficients
    to the full arbitrary nonzero exponent. Same original cubic quotient. -/
theorem padic_D2_deep (d U c Z i3:ℤ_[p])(V:ℤ_[p]ˣ)(n:ℕ)(hn:n≠0)
    (hU:U∈(IsLocalRing.maximalIdeal ℤ_[p])^n)
    (hZ:Z+(V:ℤ_[p])∈(IsLocalRing.maximalIdeal ℤ_[p])^n)
    (hd:4*d+U^3+(V:ℤ_[p])^3=0)(hc:3*c+4=0)(h3:3*i3=1)
    (h2:(2:ZMod p)≠0)(hcu:IsUnit c):
    ∃ r a e:ℤ_[p],
      let I:=IsLocalRing.maximalIdeal ℤ_[p]
      let rho:=Ideal.Quotient.mk (I^n)
      rho r=rho (2*i3) ∧ rho a=rho (4*i3*((V⁻¹:ℤ_[p]ˣ):ℤ_[p])) ∧
        rho e=rho (-4*i3*((V⁻¹:ℤ_[p]ˣ):ℤ_[p])^2) ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
        AdjoinRoot.of (cubicP d) U*(AdjoinRoot.root (cubicP d))^2=
        AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) :=by
  let I:=IsLocalRing.maximalIdeal ℤ_[p]
  let rho:=Ideal.Quotient.mk (I^n)
  let rho1:=Ideal.Quotient.mk I
  let iV:=((V⁻¹:ℤ_[p]ˣ):ℤ_[p])
  have hI:I≠⊤:=Ideal.IsMaximal.ne_top (IsLocalRing.maximalIdeal.isMaximal ℤ_[p])
  letI:Nontrivial (ℤ_[p] ⧸ I^n):=Ideal.Quotient.nontrivial_iff.mpr (fun h=>hI (top_le_iff.mp (h ▸ Ideal.pow_le_self hn)))
  have hU0:rho U=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hU
  have hU1:rho1 U=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self hn hU)
  have HZ:rho Z= -rho (V:ℤ_[p]):=by
    have H:=Ideal.Quotient.eq_zero_iff_mem.mpr hZ
    rw [map_add] at H
    exact eq_neg_of_add_eq_zero_left H
  have HZ1:rho1 Z= -rho1 (V:ℤ_[p]):=by
    have H:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self hn hZ)
    rw [map_add] at H
    exact eq_neg_of_add_eq_zero_left H
  have HD:4*rho d+(rho (V:ℤ_[p]))^3=0:=by
    have H:=congrArg rho hd
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero,hU0,zero_pow (by decide:3≠0),add_zero] using H
  have HD1:4*rho1 d+(rho1 (V:ℤ_[p]))^3=0:=by
    have H:=congrArg rho1 hd
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero,hU1,zero_pow (by decide:3≠0),add_zero] using H
  have HC:3*rho c+4=0:=by simpa only [map_add,map_mul,map_ofNat,map_zero] using congrArg rho hc
  have HC1:3*rho1 c+4=0:=by simpa only [map_add,map_mul,map_ofNat,map_zero] using congrArg rho1 hc
  have H3:3*rho i3=1:=by simpa only [map_mul,map_ofNat,map_one] using congrArg rho h3
  have H31:3*rho1 i3=1:=by simpa only [map_mul,map_ofNat,map_one] using congrArg rho1 h3
  have HV:rho (V:ℤ_[p])*rho iV=1:=by rw [←map_mul];simp [iV]
  have HV1:rho1 (V:ℤ_[p])*rho1 iV=1:=by rw [←map_mul];simp [iV]
  let f:=cubicP d
  let A:=AdjoinRoot f
  let of:=AdjoinRoot.of f
  let f₀:=AdjoinRoot.mk f (quad (2*i3) (4*i3*iV) (-4*i3*iV^2))
  let V' : Aˣ:=Units.map of.toMonoidHom V
  have Happrox:of (V:ℤ_[p])*f₀^2+of U*(AdjoinRoot.root f)^2-of c*(of Z-AdjoinRoot.root f)∈(J f)^n:=
    actual_D2_approx I n d U (V:ℤ_[p]) c Z i3 iV hU H3 HV HD HC HZ
  have HN:= (actual_D2_coeffs (rho1 d) (rho1 (V:ℤ_[p])) (rho1 Z) (rho1 c) (rho1 i3) (rho1 iV) H31 HV1 HD1 HC1 HZ1).2.2.2
  have Hu:IsUnit (Ideal.Quotient.mk (J f) f₀):=by
    apply residue_quad_unit I d
    simp only [map_mul,map_pow,map_ofNat,map_neg]
    change IsUnit (N (rho1 d) (2*rho1 i3) (4*rho1 i3*rho1 iV) (-4*rho1 i3*(rho1 iV)^2))
    rw [HN]
    exact hcu.map rho1
  have hm:f.Monic:=monic_X_pow_sub_C d (by decide)
  letI:=D5FiniteFreeAdic.padic_adjoinRoot_henselian f hm
  obtain ⟨w,hw,hwr⟩:=actual_norm_deep (J f) n hn (of U) (of c) (of Z) (AdjoinRoot.root f)
    (AdjoinRoot.root f) f₀ V' Happrox (quotient_two_unit f h2) Hu
  obtain ⟨r,a,e,hrep⟩:=cubic_repr d w
  change w=AdjoinRoot.mk f (quad r a e) at hrep
  rw [hrep] at hw hwr
  have Hdiff:AdjoinRoot.mk f (quad r a e)-f₀∈(I^n).map of:=by
    rw [Ideal.map_pow]
    exact hwr
  obtain ⟨hr,ha,he⟩:=deep_coeffs (I^n) d r a e (2*i3) (4*i3*iV) (-4*i3*iV^2) Hdiff
  exact ⟨r,a,e,hr,ha,he,hw⟩

#print axioms padic_D2_deep
end D5PadicD2Deep
