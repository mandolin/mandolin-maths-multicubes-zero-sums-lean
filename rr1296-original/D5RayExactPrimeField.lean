import D5RayPhysicalResidue
namespace D5RayExactPrimeField
open NumberField D5RayActualGroup D5RayActualFrobPrime D5RayNumberFieldLifts D5RayPhysicalResidue D5CayleyDegree Polynomial
open scoped NumberField
attribute [local instance] Ideal.Quotient.field
variable {E L:Type*}[Field E][NumberField E][Field L][NumberField L][Algebra E L]
variable (Q:Ideal (𝓞 L))[Q.IsMaximal][(Q.under (𝓞 E)).IsMaximal]
theorem actual_Fp_square (D:Data E L)(σ:Aut E L)
    (hσ:D5RaySigned.admissible (encode D σ))
    (n:ℤ)(hn:n≠0)(hnQ:(n:𝓞 L)∉Q)
    (a:Fin 7→𝓞 E)(ta ra:Fin 3→𝓞 L)
    (ha:∀i,(a i:E)=(n:E)*baseValues D i)
    (hta:∀i,(ta i:L)=(n:L)*D.tau i)
    (hra:∀i,(ra i:L)=(n:L)*D.rho i)
    (p:ℕ)(hp:p.Prime)[Fintype (F (E:=E) Q)](hcard:Fintype.card (F (E:=E) Q)=p)
    (Hf:(RingOfIntegers.mapAlgHom (k:=E) σ).IsArithFrobAt Q):
    letI : Fact p.Prime:=⟨hp⟩
    let φ: F (E:=E) Q≃+* ZMod p:=(ZMod.ringEquivOfPrime _ hp hcard).symm
    ∃v:AdjoinRoot (C (4:ZMod p)*X^3+1),IsUnit v∧v^2=
      AdjoinRoot.mk (C (4:ZMod p)*X^3+1)
        (C (φ (baseRes Q n (a 1)))*(C (φ (baseRes Q n (a 2)))-X)):=by
  letI : Fact p.Prime:=⟨hp⟩
  let ψ:ZMod p≃+*F (E:=E) Q:=ZMod.ringEquivOfPrime _ hp hcard
  haveI : CharP (K Q) p:=CharP.of_ringHom_of_ne_zero ((algebraMap (F (E:=E) Q) (K Q)).comp ψ.toRingHom) p hp.ne_zero
  haveI : ExpChar (K Q) p:=ExpChar.prime hp
  have hN:Nat.card (F (E:=E) Q)=p:=by rw [Nat.card_eq_fintype_card,hcard]
  obtain ⟨v,hu,hv⟩:=actual_prime_unit_square Q D σ hσ n hn hnQ a ta ra ha hta hra p hN Hf
  have hd:(4:F (E:=E) Q)*baseRes Q n (a 0)= -1:=base_d Q n hnQ _ (ha 0)
  exact prime_field_square p hp hcard _ _ _ hd ⟨D5CayleyActual.mkTri (baseRes Q n (a 0)) v,hu,hv⟩
/-- The actual rational coefficient represented by a scaled numerator
has the canonical unscaled rational residue, not a projective multiple. -/
theorem base_rational (n u v:ℤ)(hnQ:(n:𝓞 L)∉Q)(hv:v≠0)(a:𝓞 E)
    (ha:(a:E)=(n:E)*((u:E)/(v:E)))
    (hvF:(v:F (E:=E) Q)≠0):
    baseRes Q n a=(u:F (E:=E) Q)/(v:F (E:=E) Q):=by
  let P:=Q.under (𝓞 E)
  have hn:Ideal.Quotient.mk P (n:𝓞 E)≠0:=by
    intro h
    have H:=Ideal.Quotient.eq_zero_iff_mem.mp h
    change algebraMap (𝓞 E) (𝓞 L) (n:𝓞 E)∈Q at H
    apply hnQ
    simpa [map_intCast] using H
  have H:(a:𝓞 E)*(v:𝓞 E)=(n:𝓞 E)*(u:𝓞 E):=by
    apply RingOfIntegers.coe_injective
    rw [map_mul,map_mul,map_intCast,map_intCast,map_intCast]
    change (a:E)*(v:E)=(n:E)*(u:E)
    rw [ha]
    field_simp
  have HH:=congrArg (Ideal.Quotient.mk P) H
  simp only [map_mul,map_intCast] at HH
  unfold baseRes
  change Ideal.Quotient.mk P a/Ideal.Quotient.mk P (n:𝓞 E)=(u:F (E:=E) Q)/(v:F (E:=E) Q)
  apply (div_eq_div_iff hn hvF).2
  simpa [map_intCast,mul_comm] using HH
#print axioms actual_Fp_square
#print axioms base_rational
end D5RayExactPrimeField

