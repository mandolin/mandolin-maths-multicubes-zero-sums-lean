import D5GlobalEtaSameTarget
import D5PadicIntegralize
namespace D5PhaseScaleInverse
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5ActualPhaseInverse
variable {K:Type*}[Field K][Infinite K]

/-- Common ordinary scale on the actual six algebra changes the true
    cubic phase R by its third power, with exact w and lambda unchanged. -/
theorem scale_inverse (d A k R:K)(hk:k≠0)(hR:R≠0)
    (wstar w δ:Six d A)(L eta0:Q A)
    (hδ:IsUnit δ)
    (hW:w*star δ=scalar d A L*wstar*δ)
    (hN:star (eta0*sixNorm d A δ)=(QuadraticAlgebra.C R)*L):
    let δ':=scalar d A (QuadraticAlgebra.C k)*δ
    IsUnit δ' ∧ k^3*R≠0 ∧
      w*star δ'=scalar d A L*wstar*δ' ∧
      star (eta0*sixNorm d A δ')=(QuadraticAlgebra.C (k^3*R))*L:=by
  let δ':=scalar d A (QuadraticAlgebra.C k)*δ
  have hkQ:IsUnit (QuadraticAlgebra.C k:Q A):=(isUnit_iff_ne_zero.mpr hk).map (algebraMap K (Q A))
  have hk6:IsUnit (scalar d A (QuadraticAlgebra.C k)):=hkQ.map _
  have hsk:star (QuadraticAlgebra.C k:Q A)=QuadraticAlgebra.C k:=by
    ext <;> simp only [re_star,im_star,re_C,im_C,zero_mul,mul_zero,add_zero,neg_zero]
  refine ⟨hk6.mul hδ,mul_ne_zero (pow_ne_zero _ hk) hR,?_,?_⟩
  ·
    rw [star_mul,←scalar_star,hsk]
    calc
      _=scalar d A (QuadraticAlgebra.C k)*(w*star δ):=by ring
      _=_:=by rw [hW];ring
  ·
    rw [map_mul,sixNorm_scalar]
    have H:(eta0*((QuadraticAlgebra.C k)^3*sixNorm d A δ))=(QuadraticAlgebra.C k)^3*(eta0*sixNorm d A δ):=by ring
    rw [H,star_mul,hN,star_pow,hsk]
    change (algebraMap K (Q A)) R*L*(algebraMap K (Q A) k)^3=(algebraMap K (Q A)) (k^3*R)*L
    rw [map_mul,map_pow]
    ring

/-- Same-target inverse with all six actual δ coordinates integral.
    The one ordinary p-power normalization is part of the witness;
    R_p scales by p^(3n) and remains nonzero. -/
theorem padic_inverse_integral {p:ℕ}[Fact p.Prime]
    (d A:ℚ_[p])(hd:d≠0)(hA:A≠0)(h2:(2:ℚ_[p])≠0)(h3:(3:ℚ_[p])≠0)
    (wstar w:Six d A)(L eta0 H0:Q A)
    (hwstar:IsUnit wstar)(hL:IsUnit L)(hEta0:IsUnit eta0)(hH0:IsUnit H0)
    (hW:w*star w=(scalar d A L*star (scalar d A L))*(wstar*star wstar))
    (hN:sixNorm d A w=(L*star L)*L*H0)
    (hStar:sixNorm d A wstar*star eta0=H0*eta0):
    ∃ δ:Six d A,∃ R:ℚ_[p],∃ r a e g b s:ℤ_[p],
      IsUnit δ ∧ R≠0 ∧
      δ=⟨AdjoinRoot.mk (D5NormCoeffExact.cubicP d) (D5NormCoeffExact.quad (r:ℚ_[p]) (a:ℚ_[p]) (e:ℚ_[p])),
        AdjoinRoot.mk (D5NormCoeffExact.cubicP d) (D5NormCoeffExact.quad (g:ℚ_[p]) (b:ℚ_[p]) (s:ℚ_[p]))⟩ ∧
      w*star δ=scalar d A L*wstar*δ ∧
      star (eta0*sixNorm d A δ)=(QuadraticAlgebra.C R)*L:=by
  letI:Infinite ℚ_[p]:=Infinite.of_injective (Nat.cast:ℕ→ℚ_[p]) Nat.cast_injective
  obtain ⟨δ,R,hδ,hR,hReplay,hPhase⟩:=inverse_same_target d A hd hA h2 h3 wstar w L eta0 H0 hwstar hL hEta0 hH0 hW hN hStar
  obtain ⟨n,r,a,e,g,b,s,hInt⟩:=D5PadicIntegralize.integralize_six d A δ
  let k:ℚ_[p]:=(p:ℚ_[p])^n
  have hk:k≠0:=pow_ne_zero _ (NeZero.ne _)
  obtain ⟨hDu,hRu,hW',hN'⟩:=scale_inverse d A k R hk hR wstar w δ L eta0 hδ hReplay hPhase
  exact ⟨scalar d A (QuadraticAlgebra.C k)*δ,k^3*R,r,a,e,g,b,s,hDu,hRu,hInt,hW',hN'⟩

#print axioms scale_inverse
#print axioms padic_inverse_integral
end D5PhaseScaleInverse
