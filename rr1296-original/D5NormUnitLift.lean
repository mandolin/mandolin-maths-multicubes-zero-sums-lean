import D5CubicResidueNorm
namespace D5NormUnitLift
open D5LocalHensel
variable {R:Type*}[CommRing R]

/-- Lift a simultaneous residual binary norm equal to a unit by scaling
    both coordinates by ONE square-root unit close to 1. This avoids
    choosing different Hensel charts for individual residue factors. -/
theorem norm_unit_scale_lift (I:Ideal R)[HenselianRing R I](A B r₀ s₀:R)
    (hb:IsUnit (Ideal.Quotient.mk I B))
    (h2:IsUnit (Ideal.Quotient.mk I (2:R)))
    (h0:Ideal.Quotient.mk I (r₀^2+A*s₀^2)=Ideal.Quotient.mk I B):
    ∃ r s:R,r^2+A*s^2=B ∧ Ideal.Quotient.mk I r=Ideal.Quotient.mk I r₀ ∧
      Ideal.Quotient.mk I s=Ideal.Quotient.mk I s₀:=by
  let bar:=Ideal.Quotient.mk I
  let Z:=r₀^2+A*s₀^2
  have hZu:IsUnit (bar Z):=h0.symm ▸ hb
  letI:IsLocalHom bar:=isLocalHom_of_le_jacobson_bot I (HenselianRing.jac)
  have hz:IsUnit Z:=hZu.of_map bar Z
  let z:=hz.unit
  let Bq:=((z⁻¹:Rˣ):R)*B
  have hzZ:(z:R)=Z:=hz.unit_spec
  have Hq:bar Bq=1:=by
    unfold Bq
    rw [map_mul,←h0]
    change bar ((z⁻¹:Rˣ):R)*bar Z=1
    rw [←hzZ,←map_mul,Units.inv_mul,map_one]
  have H0:bar ((1:R)^2)=bar Bq:=by rw [one_pow,map_one,Hq]
  obtain ⟨l,hl,hl0⟩:=square_lift I Bq 1 H0 h2 (isUnit_one.map bar)
  have hl1:bar l=1:=by simpa only [map_one] using hl0
  refine ⟨l*r₀,l*s₀,?_,?_,?_⟩
  calc
    _=l^2*Z:=by unfold Z;ring
    _=((z⁻¹:Rˣ):R)*Z*B:=by rw [hl];unfold Bq;ring
    _=B:=by rw [←hzZ,Units.inv_mul,one_mul]
  · change bar (l*r₀)=bar r₀
    rw [map_mul,hl1,one_mul]
  · change bar (l*s₀)=bar s₀
    rw [map_mul,hl1,one_mul]

#print axioms norm_unit_scale_lift
end D5NormUnitLift
