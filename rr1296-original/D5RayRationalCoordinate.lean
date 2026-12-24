import D5RayNonsplitFinish
namespace D5RayRationalCoordinate
open NumberField D5RayPrincipalCorrection D5RayLocalCongruence D5RayIdealSplit D5RayModulusCoprime
open scoped NumberField nonZeroDivisors
theorem rational_principal_norm (w:𝓞 ℚ):
    Ideal.absNorm (Ideal.span ({w}:Set (𝓞 ℚ)))=(Rat.ringOfIntegersEquiv w).natAbs:=by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  have H:=Algebra.coe_norm_int w
  change ((Algebra.norm ℤ w:ℤ):ℚ)=Algebra.norm ℚ (w:ℚ) at H
  rw [Algebra.norm_self] at H
  change ((Algebra.norm ℤ w:ℤ):ℚ)=(w:ℚ) at H
  have HH:((Rat.ringOfIntegersEquiv w:ℤ):ℚ)=(w:ℚ):=Rat.ringOfIntegersEquiv_apply_coe w
  exact_mod_cast H.trans HH.symm
/-- Prepare one actual rational coordinate for ray selection; positive or
negative integer values are allowed and no common scalar is removed. -/
theorem prepare_coordinate (old m:ℤ)(hOld:old≠0)(S:Finset ℕ)
    (hMod:∀p:ℕ,p.Prime→p∣m.natAbs→p∈S):
    ∃I J:Ideal (𝓞 ℚ),
      Ideal.span ({Rat.ringOfIntegersEquiv.symm old}:Set (𝓞 ℚ))=I*J∧
      I≠⊥∧(∀p:ℕ,p.Prime→p∣I.absNorm→p∈S)∧
      (∀p:ℕ,p.Prime→p∈S→¬p∣J.absNorm)∧
      IsCoprime J (Ideal.span {(m:𝓞 ℚ)}):=by
  have hW:Rat.ringOfIntegersEquiv.symm old≠0:=by
    intro h
    apply hOld
    simpa using congrArg Rat.ringOfIntegersEquiv h
  have hW0:Ideal.span ({Rat.ringOfIntegersEquiv.symm old}:Set (𝓞 ℚ))≠⊥:=by simpa using hW
  obtain ⟨I,J,H,HI,HJ⟩:=split_support (Ideal.span ({Rat.ringOfIntegersEquiv.symm old}:Set (𝓞 ℚ))) hW0 S
  have HI0:I≠⊥:=by intro h;apply hW0;rw [H,h,←Ideal.zero_eq_bot,zero_mul]
  exact ⟨I,J,H,HI0,HI,HJ,coprime_modulus J m S hMod HJ⟩
/-- Actual principal correction of one coordinate over Q, from the
one specified prime ideal and its local ray congruence. The resulting
ordinary integer has exact modulus and absolute value I.absNorm * p. -/
theorem corrected_coordinate (old m:ℤ)(hm:m≠0)
    (I J P:Ideal (𝓞 ℚ))(HI:I≠⊥)
    (hOld:Ideal.span ({Rat.ringOfIntegersEquiv.symm old}:Set (𝓞 ℚ))=I*J)
    (η:ℚ)(hEta:FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ η*(J:FI (K:=ℚ))=(P:FI (K:=ℚ)))
    (hLocal:∀Q:Ideal (𝓞 ℚ),∀hQ:Q.IsMaximal,(m:𝓞 ℚ)∈Q→
      letI : Q.IsMaximal:=hQ
      ∃u:Localization.AtPrime Q,localToField Q u=(η-1)/(m:ℚ))
    (p:ℕ)(hp:p.Prime)(hP:P.absNorm=p):
    ∃x:ℤ,x≠0∧m∣x-old∧x.natAbs=I.absNorm*p:=by
  have hLoc:∀Q:Ideal (𝓞 ℚ),Q.IsMaximal→(m:𝓞 ℚ)∈Q→
    ∃b z:𝓞 ℚ,b∉Q∧(z:ℚ)=(b:ℚ)*((η-1)/(m:ℚ)):=by
    intro Q hQ hM
    letI : Q.IsMaximal:=hQ
    exact local_witness Q _ (hLocal Q hQ hM)
  obtain ⟨a,b,z,v,hη,hA,hB⟩:=local_ray_fraction η m hm hLoc
  obtain ⟨w,t,_,hW,hT⟩:=same_prime_integral (Rat.ringOfIntegersEquiv.symm old) I J P η a b 1 v z m hOld hEta hη hA (by simpa using hB)
  let x:=Rat.ringOfIntegersEquiv w
  have HN:x.natAbs=I.absNorm*p:=by rw [←rational_principal_norm w,hW,map_mul,hP]
  have hN:I.absNorm≠0:=by intro H;exact HI (Ideal.absNorm_eq_zero_iff.mp H)
  refine ⟨x,?_,?_,HN⟩
  · intro H
    rw [H,Int.natAbs_zero] at HN
    exact (mul_ne_zero hN hp.ne_zero) HN.symm
  · refine ⟨Rat.ringOfIntegersEquiv t,?_⟩
    have H:=congrArg Rat.ringOfIntegersEquiv hT
    simpa [x,map_sub,map_mul,map_intCast] using H
#print axioms rational_principal_norm
#print axioms prepare_coordinate
#print axioms corrected_coordinate
end D5RayRationalCoordinate


