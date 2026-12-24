import D5PhaseScaleInverse
namespace D5IntegralizeR
open QuadraticAlgebra Polynomial D5SixNormBridge D5SixNormLaws D5NormCoeffExact D5GeneralCubicRepr D5PadicIntegralize
variable {p:ℕ}[Fact p.Prime]
theorem integralize_six_R (d A R:ℚ_[p])(hR:R≠0)(u:Six d A):
    ∃ n:ℕ,∃ r a e g b s:ℤ_[p],0≤(((p:ℚ_[p])^n)^3*R).valuation ∧
      scalar d A (QuadraticAlgebra.C ((p:ℚ_[p])^n))*u=
      ⟨AdjoinRoot.mk (cubicP d) (quad (r:ℚ_[p]) (a:ℚ_[p]) (e:ℚ_[p])),
        AdjoinRoot.mk (cubicP d) (quad (g:ℚ_[p]) (b:ℚ_[p]) (s:ℚ_[p]))⟩:=by
  obtain ⟨r,a,e,hr⟩:=cubic_repr d u.re
  obtain ⟨g,b,s,hs⟩:=cubic_repr d u.im
  let coords:Fin 7→ℚ_[p]:= ![r,a,e,g,b,s,R]
  obtain ⟨n,hn⟩:=integralize_fin coords
  let P:ℚ_[p]:=(p:ℚ_[p])^n
  let y:Fin 7→ℤ_[p]:=fun i=>⟨P*coords i,hn i⟩
  have hP:P≠0:=pow_ne_zero _ (NeZero.ne _)
  have hPn:0≤P.valuation:=by unfold P;rw [Padic.valuation_pow,Padic.valuation_p];omega
  have HR:0≤(P*R).valuation:=(Padic.norm_le_one_iff_val_nonneg _).1 (hn 6)
  have H3:0≤(P^3*R).valuation:=by
    rw [Padic.valuation_mul hP hR] at HR
    rw [Padic.valuation_mul (pow_ne_zero _ hP) hR,Padic.valuation_pow]
    omega
  refine ⟨n,y 0,y 1,y 2,y 3,y 4,y 5,H3,?_⟩
  have Hr:u.re=AdjoinRoot.mk (cubicP d) (quad r a e):=hr
  have Hs:u.im=AdjoinRoot.mk (cubicP d) (quad g b s):=hs
  have Hu:u=⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad g b s)⟩:=by ext <;> assumption
  rw [Hu]
  change (⟨AdjoinRoot.of (cubicP d) P,AdjoinRoot.of (cubicP d) 0⟩:Six d A)*_ =_
  ext <;> simp only [re_mul,im_mul,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  · change AdjoinRoot.of (cubicP d) P*AdjoinRoot.mk (cubicP d) (quad r a e)=
      AdjoinRoot.mk (cubicP d) (quad (P*r) (P*a) (P*e))
    exact (D5CayleyActual.mk_scale d P ⟨r,a,e⟩).symm
  · change AdjoinRoot.of (cubicP d) P*AdjoinRoot.mk (cubicP d) (quad g b s)=
      AdjoinRoot.mk (cubicP d) (quad (P*g) (P*b) (P*s))
    exact (D5CayleyActual.mk_scale d P ⟨g,b,s⟩).symm


/-- Actual local δ normalization with nonnegative local ordinary R valuation,
    precisely the input expected by the earlier commonScale theorem. -/
theorem padic_inverse_nonnegative_R
    (d A:ℚ_[p])(hd:d≠0)(hA:A≠0)(h2:(2:ℚ_[p])≠0)(h3:(3:ℚ_[p])≠0)
    (wstar w:Six d A)(L eta0 H0:Q A)
    (hwstar:IsUnit wstar)(hL:IsUnit L)(hEta0:IsUnit eta0)(hH0:IsUnit H0)
    (hW:w*star w=(scalar d A L*star (scalar d A L))*(wstar*star wstar))
    (hN:sixNorm d A w=(L*star L)*L*H0)
    (hStar:sixNorm d A wstar*star eta0=H0*eta0):
    ∃ δ:Six d A,∃ R:ℚ_[p],∃ r a e g b s:ℤ_[p],
      IsUnit δ ∧ R≠0 ∧ 0≤R.valuation ∧
      δ=⟨AdjoinRoot.mk (cubicP d) (quad (r:ℚ_[p]) (a:ℚ_[p]) (e:ℚ_[p])),
        AdjoinRoot.mk (cubicP d) (quad (g:ℚ_[p]) (b:ℚ_[p]) (s:ℚ_[p]))⟩ ∧
      w*star δ=scalar d A L*wstar*δ ∧
      star (eta0*sixNorm d A δ)=(QuadraticAlgebra.C R)*L:=by
  letI:Infinite ℚ_[p]:=Infinite.of_injective (Nat.cast:ℕ→ℚ_[p]) Nat.cast_injective
  obtain ⟨δ,R,hδ,hR,hReplay,hPhase⟩:=D5ActualPhaseInverse.inverse_same_target d A hd hA h2 h3 wstar w L eta0 H0 hwstar hL hEta0 hH0 hW hN hStar
  obtain ⟨n,r,a,e,g,b,s,hRv,hInt⟩:=integralize_six_R d A R hR δ
  let k:ℚ_[p]:=(p:ℚ_[p])^n
  have hk:k≠0:=pow_ne_zero _ (NeZero.ne _)
  obtain ⟨hDu,hRu,hW',hN'⟩:=D5PhaseScaleInverse.scale_inverse d A k R hk hR wstar w δ L eta0 hδ hReplay hPhase
  exact ⟨scalar d A (QuadraticAlgebra.C k)*δ,k^3*R,r,a,e,g,b,s,hDu,hRu,hRv,hInt,hW',hN'⟩

#print axioms integralize_six_R
#print axioms padic_inverse_nonnegative_R
end D5IntegralizeR
