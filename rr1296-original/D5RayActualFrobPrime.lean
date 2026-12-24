import D5RayNumberFieldLifts
import D5RayActualResidueSquare
namespace D5RayActualFrobPrime
open NumberField D5RayActualGroup D5RayPrimeLocalization D5RayCommonDenominator D5RayNumberFieldLifts D5CayleyDegree Polynomial
open scoped NumberField
attribute [local instance] Ideal.Quotient.field
variable {E L:Type*}[Field E][NumberField E][Field L][NumberField L][Algebra E L]
variable (Q:Ideal (𝓞 L))[Q.IsMaximal][(Q.under (𝓞 E)).IsMaximal]
abbrev F:= (𝓞 E)⧸Q.under (𝓞 E)
abbrev K:= (𝓞 L)⧸Q
noncomputable def baseRes (n:ℤ)(a:𝓞 E):F (E:=E) Q:=
  Ideal.Quotient.mk (Q.under (𝓞 E)) a / Ideal.Quotient.mk (Q.under (𝓞 E)) (n:𝓞 E)
/-- Actual source roots, chosen before the prime, reduce through one
number-field integer localization. The arithmetic Frobenius law is Mathlib's
actual ideal-based predicate, not six independent Frobenius assumptions. -/
theorem actual_prime_unit_square (D:Data E L)(σ:Aut E L)
    (hσ:D5RaySigned.admissible (encode D σ))
    (n:ℤ)(hn:n≠0)(hnQ:(n:𝓞 L)∉Q)
    (a:Fin 7→𝓞 E)(ta ra:Fin 3→𝓞 L)
    (ha:∀i,(a i:E)=(n:E)*baseValues D i)
    (hta:∀i,(ta i:L)=(n:L)*D.tau i)
    (hra:∀i,(ra i:L)=(n:L)*D.rho i)
    (p:ℕ)[Finite (F (E:=E) Q)][ExpChar (K Q) p]
    (hcard:Nat.card (F (E:=E) Q)=p)
    (Hf:(RingOfIntegers.mapAlgHom (k:=E) σ).IsArithFrobAt Q):
    ∃v:Tri (F (E:=E) Q),IsUnit (D5CayleyActual.mkTri (baseRes Q n (a 0)) v) ∧
      (D5CayleyActual.mkTri (baseRes Q n (a 0)) v)^2=
        AdjoinRoot.mk (D5NormCoeffExact.cubicP (baseRes Q n (a 0)))
          (C (baseRes Q n (a 1))*(C (baseRes Q n (a 2))-X)):=by
  letI := Fintype.ofFinite (F (E:=E) Q)
  let j:=algebraMap (𝓞 L) L
  let ι:=toField (L:=L) n hn
  let r0:=Ideal.Quotient.mk Q
  have hnK:r0 (n:𝓞 L)≠0:=fun h=>hnQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let res:=awayMap r0 (n:𝓞 L) hnK
  let φ:=algebraMap (F (E:=E) Q) (K Q)
  let b:Fin 7→Localization.Away (n:𝓞 L):=fun i=>frac (n:𝓞 L) (algebraMap (𝓞 E) (𝓞 L) (a i))
  let t:Fin 3→Localization.Away (n:𝓞 L):=fun i=>frac (n:𝓞 L) (ta i)
  let u:Fin 3→Localization.Away (n:𝓞 L):=fun i=>frac (n:𝓞 L) (ra i)
  let σ0:=RingOfIntegers.mapAlgHom (k:=E) σ
  let t':Fin 3→Localization.Away (n:𝓞 L):=fun i=>frac (n:𝓞 L) (σ0 (ta i))
  let u':Fin 3→Localization.Away (n:𝓞 L):=fun i=>frac (n:𝓞 L) (σ0 (ra i))
  have hb:∀i,ι (b i)=algebraMap E L (baseValues D i):=by
    intro i
    apply lift_fraction
    change algebraMap E L (a i:E)=_
    rw [ha,map_mul,map_intCast]
  have ht:∀i,ι (t i)=D.tau i:=fun i=>lift_fraction n hn _ _ (hta i)
  have hu:∀i,ι (u i)=D.rho i:=fun i=>lift_fraction n hn _ _ (hra i)
  have ht':∀i,ι (t' i)=σ (D.tau i):=by
    intro i
    apply lift_fraction
    change σ (ta i:L)=_
    rw [hta,map_mul,map_intCast]
  have hu':∀i,ι (u' i)=σ (D.rho i):=by
    intro i
    apply lift_fraction
    change σ (ra i:L)=_
    rw [hra,map_mul,map_intCast]
  have Hn:σ0 (n:𝓞 L)=(n:𝓞 L):=map_intCast σ0 n
  have Ft:∀i,frobenius (K Q) p (res (t i))=res (t' i):=fun i=>
    arithmetic_frac_frob p Q σ0 Hf hcard _ _ hnQ Hn
  have Fr:∀i,frobenius (K Q) p (res (u i))=res (u' i):=fun i=>
    arithmetic_frac_frob p Q σ0 Hf hcard _ _ hnQ Hn
  have Hb:∀i,res (b i)=φ (baseRes Q n (a i)):=by
    intro i
    unfold res b baseRes
    rw [away_frac,map_div₀]
    simp [φ,r0,Ideal.Quotient.algebraMap_mk_of_liesOver]
  have Hd:ι (b 0)= -1/4:=by rw [hb];simp [baseValues,map_neg,map_div₀,map_ofNat]
  have HC:ι (b 1)=algebraMap E L D.c:=by rw [hb];rfl
  have HS:ι (b 2)=algebraMap E L D.s:=by rw [hb];rfl
  have H3:ι (b 6)=(3:L)⁻¹:=by rw [hb];simp [baseValues,map_inv₀,map_ofNat]
  have HDinv:ι (b 3)=(-1/4:L)⁻¹:=by rw [hb];simp [baseValues,map_neg,map_inv₀,map_div₀,map_ofNat]
  have HCinv:ι (b 4)=(algebraMap E L D.c)⁻¹:=by rw [hb];simp [baseValues,map_inv₀,map_ofNat]
  have HNinv:ι (b 5)=((algebraMap E L D.s)^3+1/4)⁻¹:=by rw [hb];simp [baseValues,map_inv₀,map_add,map_pow,map_div₀,map_ofNat]
  have HD0:baseRes Q n (a 0)≠0:=by
    intro h
    have H:=away_nonzero_from_inverse n hn res (b 0) (b 3) (by rw [Hd,HDinv];norm_num)
    apply H
    rw [Hb,h,map_zero]
  have HC0:baseRes Q n (a 1)≠0:=by
    intro h
    have H:=away_nonzero_from_inverse n hn res (b 1) (b 4) (by rw [HC,HCinv,mul_inv_cancel₀ ((_root_.map_ne_zero _).2 D.c_ne)])
    apply H
    rw [Hb,h,map_zero]
  have HN0:(baseRes Q n (a 2))^3≠baseRes Q n (a 0):=by
    intro h
    have H:=away_nonzero_from_inverse n hn res ((b 2)^3-b 0) (b 5) (by
      rw [map_sub,map_pow,HS,Hd,HNinv,neg_div,sub_neg_eq_add,mul_inv_cancel₀]
      exact (_root_.map_ne_zero (algebraMap E L)).2 (norm_guard D) |> fun h => by simpa [map_add,map_pow,map_div₀,map_ofNat] using h)
    apply H
    rw [map_sub,map_pow,Hb,Hb,←map_pow,h,sub_self]
  have H30:(3:K Q)≠0:=by
    intro h
    have H:=away_nonzero_from_inverse n hn res (3:Localization.Away (n:𝓞 L)) (b 6) (by rw [map_ofNat,H3];norm_num)
    apply H
    rw [map_ofNat,h]
  have hcF:Fintype.card (F (E:=E) Q)=p:=by rwa [←Nat.card_eq_fintype_card]
  exact D5RayActualResidueSquare.from_integral_model p D σ hσ ι (toField_inj n hn) res φ hcF
    t u t' u' ht hu ht' hu' Ft Fr (b 0) (b 1) (b 2) Hd HC HS _ _ _ (Hb 0) (Hb 1) (Hb 2) HD0 HC0 HN0 H30
#print axioms actual_prime_unit_square
end D5RayActualFrobPrime



