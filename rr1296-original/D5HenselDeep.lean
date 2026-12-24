import D5PadicResidue
namespace D5HenselDeep
open D5LocalHensel
variable {R:Type*}[CommRing R]

/-- A simple square root can be lifted while preserving any already
    prescribed full ideal power, not just the first residue digit. -/
theorem square_lift_deep (I:Ideal R)[HenselianRing R I](e:ℕ)(he:e≠0)
    (s a₀:R)(h0:a₀^2-s∈I^e)
    (h2:IsUnit (Ideal.Quotient.mk I (2:R)))
    (hu:IsUnit (Ideal.Quotient.mk I a₀)):
    ∃ a:R,a^2=s ∧ a-a₀∈I^e :=by
  have H0:Ideal.Quotient.mk I (a₀^2)=Ideal.Quotient.mk I s:=
    Ideal.Quotient.eq.mpr (Ideal.pow_le_self he h0)
  obtain ⟨a,ha,hres⟩:=square_lift I s a₀ H0 h2 hu
  have Hsum:IsUnit (Ideal.Quotient.mk I (a+a₀)):=by
    have H2 : IsUnit (2:R ⧸ I) := by simpa only [map_ofNat] using h2
    rw [map_add,hres,←two_mul]
    exact H2.mul hu
  letI : IsLocalHom (Ideal.Quotient.mk I):=isLocalHom_of_le_jacobson_bot I (HenselianRing.jac)
  obtain ⟨u,huval⟩:=IsUnit.of_map (Ideal.Quotient.mk I) (a+a₀) Hsum
  have Hp:(a+a₀)*(a-a₀)∈I^e:=by
    have H:(a+a₀)*(a-a₀)= -(a₀^2-s):=by
      calc
        _=a^2-a₀^2:=by ring
        _= _ :=by rw [ha]; ring
    rw [H]
    exact (I^e).neg_mem h0
  have Hm:((u⁻¹:Rˣ):R)*((a+a₀)*(a-a₀))∈I^e:=(I^e).mul_mem_left _ Hp
  rw [←huval,←mul_assoc,Units.inv_mul,one_mul] at Hm
  exact ⟨a,ha,Hm⟩

/-- Actual U-vanishing branch preserving a prescribed approximate
    root through arbitrary power of the same ideal. -/
theorem actual_norm_deep (I:Ideal R)[HenselianRing R I](e:ℕ)(he:e≠0)
    (U c Z theta g f₀:R)(V:Rˣ)
    (h0:(V:R)*f₀^2+U*g^2-c*(Z-theta)∈I^e)
    (h2:IsUnit (Ideal.Quotient.mk I (2:R)))
    (hu:IsUnit (Ideal.Quotient.mk I f₀)):
    ∃ f:R,(V:R)*f^2+U*g^2=c*(Z-theta) ∧ f-f₀∈I^e:=by
  let s:R:=((V⁻¹:Rˣ):R)*(c*(Z-theta)-U*g^2)
  have H:f₀^2-s=((V⁻¹:Rˣ):R)*((V:R)*f₀^2+U*g^2-c*(Z-theta)):=by
    unfold s
    simp only [mul_sub,mul_add,←mul_assoc,Units.inv_mul,one_mul]
    ring
  have hs:f₀^2-s∈I^e:=H ▸ (I^e).mul_mem_left _ h0
  obtain ⟨f,hf,hres⟩:=square_lift_deep I e he s f₀ hs h2 hu
  refine ⟨f,?_,hres⟩
  rw [hf]
  unfold s
  rw [←mul_assoc,Units.mul_inv,one_mul]
  ring

#print axioms square_lift_deep
#print axioms actual_norm_deep
end D5HenselDeep
