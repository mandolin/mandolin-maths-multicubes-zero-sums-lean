import D5LocalNormGroups
import Mathlib.RingTheory.Henselian

namespace D5LocalHensel
open Polynomial
variable {R:Type*}[CommRing R]

/-- Actual monic square lift in a Henselian quotient. It applies to the
    whole finite étale algebra, not merely a chosen residue factor. -/
theorem square_lift (I:Ideal R)[HenselianRing R I](s a₀:R)
    (h0:Ideal.Quotient.mk I (a₀^2)=Ideal.Quotient.mk I s)
    (h2:IsUnit (Ideal.Quotient.mk I (2:R)))
    (hu:IsUnit (Ideal.Quotient.mk I a₀)):
    ∃ a:R,a^2=s ∧ Ideal.Quotient.mk I a=Ideal.Quotient.mk I a₀:=by
  let f:Polynomial R:=X^2-C s
  have hm:f.Monic:=monic_X_pow_sub_C s (by decide)
  have hr:f.eval a₀∈I:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    simp [f,h0]
  have hd:IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)):=by
    simp [f]
    exact ⟨by simpa only [map_ofNat, one_add_one_eq_two] using h2,hu⟩
  obtain ⟨a,ha,hc⟩:=HenselianRing.is_henselian f hm a₀ hr hd
  refine ⟨a,?_,?_⟩
  · exact sub_eq_zero.mp (by simpa [f,Polynomial.IsRoot] using ha)
  · rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact hc

/-- Independent of locality: at p|U, the source chooses any g and lifts
    f to V f²+U g²=c(Z−θ) at the prescribed residue. V a unit. -/
theorem actual_norm_U_lift (I:Ideal R)[HenselianRing R I]
    (U c Z theta g f₀:R)(V:Rˣ)
    (hU:U∈I)
    (h0:Ideal.Quotient.mk I ((V:R)*f₀^2)=Ideal.Quotient.mk I (c*(Z-theta)))
    (h2:IsUnit (Ideal.Quotient.mk I (2:R)))
    (hu:IsUnit (Ideal.Quotient.mk I f₀)):
    ∃ f:R,(V:R)*f^2+U*g^2=c*(Z-theta) ∧
      Ideal.Quotient.mk I f=Ideal.Quotient.mk I f₀:=by
  let s:R:=((V⁻¹:Rˣ):R)*(c*(Z-theta)-U*g^2)
  have hq:Ideal.Quotient.mk I U=0:=(Ideal.Quotient.eq_zero_iff_mem).2 hU
  have hs:Ideal.Quotient.mk I (f₀^2)=Ideal.Quotient.mk I s:=by
    unfold s
    simp only [map_mul,map_sub,hq,zero_mul,sub_zero]
    simp only [map_mul,map_sub] at h0
    rw [←h0,←mul_assoc,←map_mul,Units.inv_mul, map_one, one_mul]
  obtain ⟨f,hf,hres⟩:=square_lift I s f₀ hs h2 hu
  refine ⟨f,?_,hres⟩
  rw [hf]
  unfold s
  rw [←mul_assoc,Units.mul_inv,one_mul]
  ring

/-- Exact symmetric V-vanishing branch, U a unit and f arbitrary. -/
theorem actual_norm_V_lift (I:Ideal R)[HenselianRing R I]
    (V c Z theta f g₀:R)(U:Rˣ)
    (hV:V∈I)
    (h0:Ideal.Quotient.mk I ((U:R)*g₀^2)=Ideal.Quotient.mk I (c*(Z-theta)))
    (h2:IsUnit (Ideal.Quotient.mk I (2:R)))
    (hu:IsUnit (Ideal.Quotient.mk I g₀)):
    ∃ g:R,V*f^2+(U:R)*g^2=c*(Z-theta) ∧
      Ideal.Quotient.mk I g=Ideal.Quotient.mk I g₀:=by
  obtain ⟨g,hg,hres⟩:=actual_norm_U_lift I V c Z theta f g₀ U hV h0 h2 hu
  exact ⟨g,(add_comm _ _).trans hg,hres⟩

#print axioms square_lift
#print axioms actual_norm_U_lift
#print axioms actual_norm_V_lift
end D5LocalHensel
