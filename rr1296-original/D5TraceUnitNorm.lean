import D5SmallPrimeNormClass
namespace D5TraceUnitNorm
open Polynomial
variable {R:Type*}[CommRing R]
/-- Actual 2-adic unramified trace-form correction: a single near-one
    norm unit is lifted by a polynomial with true unit derivative at 0,
    not by square Hensel with derivative 2. -/
theorem trace_unit_lift (I:Ideal R)[HenselianRing R I](q:Rˣ)(B a0:R)
    (hB:IsUnit (Ideal.Quotient.mk I B))
    (ha:Ideal.Quotient.mk I (a0^2)=Ideal.Quotient.mk I B):
    ∃ a b:R,a^2+a*b+(q:R)*b^2=B:=by
  let bar:=Ideal.Quotient.mk I
  letI:IsLocalHom bar:=isLocalHom_of_le_jacobson_bot I (HenselianRing.jac)
  have hAu:IsUnit a0:=by
    have H:IsUnit (bar a0*bar a0):=by rw [←map_mul,←pow_two,ha];exact hB
    exact (isUnit_of_mul_isUnit_left H).of_map bar a0
  let u:=hAu.unit
  let v:R:=((u⁻¹:Rˣ):R)^2*B
  have hu:(u:R)=a0:=hAu.unit_spec
  have Hq:bar v=1:=by
    unfold v
    rw [map_mul,map_pow,←ha,←hu,map_pow,←mul_pow,←map_mul,Units.inv_mul,map_one,one_pow]
  let b:Polynomial R:=X^2+C (((q⁻¹:Rˣ):R))*X+C ((((q⁻¹:Rˣ):R))*(1-v))
  have hm:b.Monic:=by
    unfold b
    rw [add_assoc]
    apply monic_X_pow_add
    compute_degree!
  have hr:b.eval 0∈I:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    simp [b,map_mul,map_sub,Hq,bar]
  have hd:IsUnit (bar (b.derivative.eval 0)):=by
    have E:b.derivative.eval 0=((q⁻¹:Rˣ):R):=by simp [b,derivative_pow]
    rw [E]
    exact (Units.isUnit _).map bar
  obtain ⟨t,ht,_⟩:=HenselianRing.is_henselian b hm 0 hr hd
  have HT:t^2+((q⁻¹:Rˣ):R)*t+((q⁻¹:Rˣ):R)*(1-v)=0:=by
    simpa only [b,Polynomial.IsRoot,eval_add,eval_mul,eval_pow,eval_X,eval_C] using ht
  have hq:(q:R)*((q⁻¹:Rˣ):R)=1:=Units.mul_inv q
  have Ht:1+t+(q:R)*t^2=v:=by
    linear_combination (q:R)*HT-(t+1-v)*hq
  refine ⟨a0,a0*t,?_⟩
  calc
    _=a0^2*(1+t+(q:R)*t^2):=by ring
    _=a0^2*v:=by rw [Ht]
    _=B:=by
      unfold v
      rw [←hu,←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]

#print axioms trace_unit_lift
end D5TraceUnitNorm

