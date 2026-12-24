import D5PadicCubicUnitFull
namespace D5CubicLinearSplit
open Polynomial
variable {R:Type*}[CommRing R]

/-- Simple root of the actual cubic over a Henselian ring. -/
theorem cubic_root_lift (I:Ideal R)[HenselianRing R I](d a₀:R)
    (h0:Ideal.Quotient.mk I (a₀^3)=Ideal.Quotient.mk I d)
    (h3:IsUnit (Ideal.Quotient.mk I (3:R)))(hu:IsUnit (Ideal.Quotient.mk I a₀)):
    ∃ α:R,α^3=d ∧ Ideal.Quotient.mk I α=Ideal.Quotient.mk I a₀:=by
  let f:Polynomial R:=X^3-C d
  have hm:f.Monic:=monic_X_pow_sub_C d (by decide)
  have hr:f.eval a₀∈I:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    simp [f,h0]
  have hd:IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)):=by
    simp only [f,derivative_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_pow,eval_X,eval_C,eval_natCast,map_mul,map_pow]
    change IsUnit ((Ideal.Quotient.mk I) (3:R)*(Ideal.Quotient.mk I) a₀^2)
    exact h3.mul (hu.pow 2)
  obtain ⟨a,ha,hc⟩:=HenselianRing.is_henselian f hm a₀ hr hd
  exact ⟨a,sub_eq_zero.mp (by simpa [f,Polynomial.IsRoot] using ha),Ideal.Quotient.eq.mpr hc⟩

noncomputable def lin (α:R):Polynomial R:=X-C α
noncomputable def compQ (α:R):Polynomial R:=X^2+C α*X+C (α^2)

theorem cubic_factor (d α:R)(hα:α^3=d):
    D5NormCoeffExact.cubicP d=lin α*compQ α:=by
  unfold D5NormCoeffExact.cubicP lin compQ
  rw [←hα]
  simp only [map_pow]
  ring

theorem compQ_eval (α:R):(compQ α).eval α=3*α^2:=by unfold compQ;simp;ring

/-- Actual Bezout witness: quadratic factor coprime to the linear
    factor using the true unit 3α². -/
theorem cubic_linear_coprime (α:R)(hu:IsUnit (3*α^2)):
    IsCoprime (lin α) (compQ α):=by
  let k:=((hu.unit⁻¹:Rˣ):R)
  have hk:k*(3*α^2)=1:=by
    calc
      _=k*(hu.unit:R):=congrArg (fun z:R=>k*z) hu.unit_spec.symm
      _=1:=Units.inv_mul _
  refine ⟨-(C k)*(X+C (2*α)),C k,?_⟩
  have H:C k * C (3*α^2)=1:=by rw [←map_mul,hk,map_one]
  unfold lin compQ
  simp only [map_mul,map_ofNat,map_pow] at H ⊢
  linear_combination H

/-- Actual original cubic quotient decomposes over integral ring, not
    merely after reducing mod p or passing to a splitting field. -/
noncomputable def cubic_linear_crt (d α:R)(hα:α^3=d)(hu:IsUnit (3*α^2)):
    AdjoinRoot (D5NormCoeffExact.cubicP d) ≃+* AdjoinRoot (lin α) × AdjoinRoot (compQ α):=by
  let I:Ideal (Polynomial R):=Ideal.span {lin α}
  let J:Ideal (Polynomial R):=Ideal.span {compQ α}
  have hIJ:IsCoprime I J:=(Ideal.isCoprime_span_singleton_iff _ _).2 (cubic_linear_coprime α hu)
  have H:Ideal.span {D5NormCoeffExact.cubicP d}=I⊓J:=by
    rw [←Ideal.mul_eq_inf_of_isCoprime hIJ]
    change _=Ideal.span {lin α}*Ideal.span {compQ α}
    rw [Ideal.span_singleton_mul_span_singleton,←cubic_factor d α hα]
  exact (Ideal.quotEquivOfEq H).trans (Ideal.quotientInfEquivQuotientProd I J hIJ)

theorem cubic_crt_mk (d α:R)(hα:α^3=d)(hu:IsUnit (3*α^2))(f:Polynomial R):
    cubic_linear_crt d α hα hu (AdjoinRoot.mk (D5NormCoeffExact.cubicP d) f)=
      (AdjoinRoot.mk (lin α) f,AdjoinRoot.mk (compQ α) f):=by rfl

#print axioms cubic_root_lift
#print axioms cubic_factor
#print axioms compQ_eval
#print axioms cubic_linear_coprime
#print axioms cubic_crt_mk
end D5CubicLinearSplit
