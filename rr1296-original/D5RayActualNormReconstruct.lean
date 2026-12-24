import D5RayModulusCoprime
namespace D5RayActualNormReconstruct
open NumberField D5RayPrincipalCorrection D5RayLocalCongruence D5RayIdealSplit D5RayModulusCoprime D5RayIntegralLattice D5RayNormLattice D5RayPrimeIdealNorm
open scoped NumberField nonZeroDivisors
variable (D:ℤ) [Fact (∀r:ℚ,r^2≠(D:ℚ)+0*r)]
local instance : NumberField (E D) where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance
theorem W_integral (A B a b:ℤ):IsIntegral ℤ (W D A B a b):=by
  have H:W D A B a b=((2*A*a+B*b:ℤ):E D)+(b:E D)*root D:=by
    ext <;> simp [W,root,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
  rw [H]
  exact (isIntegral_intCast _).add ((isIntegral_intCast _).mul (root_integral D))
theorem W_nonzero (A B C a b:ℤ)(hD:D=B^2-4*A*C)(hA:A≠0)(hG:G A B C a b≠0):
    W D A B a b≠0:=by
  intro H
  have HH:=actual_algebra_norm D A B C a b hD
  rw [H,Algebra.norm_zero] at HH
  have E:4*A*G A B C a b≠0:=mul_ne_zero (mul_ne_zero (by decide) hA) hG
  exact (Int.cast_ne_zero.mpr E : ((4*A*G A B C a b:ℤ):ℚ)≠0) HH.symm
/-- Form the actual old principal ideal, split its actual prime factors,
and show prime-to-S factor J is coprime to the actual modulus. -/
theorem prepare_lattice_ideal (A B C a b M:ℤ)(S:Finset ℕ)(hD:D=B^2-4*A*C)
    (hA:A≠0)(hG:G A B C a b≠0)
    (hMod:∀p:ℕ,p.Prime→p∣(4*A*D*M).natAbs→p∈S):
    ∃wstar:𝓞 (E D),∃I J:Ideal (𝓞 (E D)),
      (wstar:E D)=W D A B a b ∧wstar≠0 ∧
      Ideal.span ({wstar}:Set (𝓞 (E D)))=I*J ∧
      (∀p:ℕ,p.Prime→p∣I.absNorm→p∈S) ∧
      (∀p:ℕ,p.Prime→p∈S→¬p∣J.absNorm) ∧
      IsCoprime J (Ideal.span {((4*A*D*M:ℤ):𝓞 (E D))}):=by
  let wstar:𝓞 (E D):=⟨W D A B a b,W_integral D A B a b⟩
  have hw:wstar≠0:=fun h=>W_nonzero D A B C a b hD hA hG (by
    have HH:=congrArg (algebraMap (𝓞 (E D)) (E D)) h
    rw [map_zero] at HH
    exact HH)
  have hI0:Ideal.span ({wstar}:Set (𝓞 (E D)))≠⊥:=by simpa using hw
  obtain ⟨I,J,hIJ,hI,hJ⟩:=split_support (Ideal.span ({wstar}:Set (𝓞 (E D)))) hI0 S
  exact ⟨wstar,I,J,rfl,hw,hIJ,hI,hJ,coprime_modulus J _ S hMod hJ⟩
/-- Actual same prime principal correction and local ray congruence return
a genuine original integer pair. The nonzero old generator and exact
selected ideal are not replaced by a normalized or projective pair. -/
theorem reconstruct_lattice (A B C a b M:ℤ)(S:Finset ℕ)(hD:D=B^2-4*A*C)
    (hA:A≠0)(hD0:D≠0)(hM:M≠0)
    (wstar:𝓞 (E D))(hw:(wstar:E D)=W D A B a b)(hw0:wstar≠0)
    (I J P:Ideal (𝓞 (E D)))(hOld:Ideal.span ({wstar}:Set (𝓞 (E D)))=I*J)
    (hI:∀p:ℕ,p.Prime→p∣I.absNorm→p∈S)
    (η:E D)(hη0:η≠0)
    (hEta:FractionalIdeal.spanSingleton (𝓞 (E D))⁰ η*(J:FI (K:=E D))=(P:FI (K:=E D)))
    (hLocal:∀Q:Ideal (𝓞 (E D)),Q.IsMaximal→((4*A*D*M:ℤ):𝓞 (E D))∈Q→
      ∃b z:𝓞 (E D),b∉Q∧(z:E D)=(b:E D)*((η-1)/((4*A*D*M:ℤ):E D)))
    (p:ℕ)(hp:p.Prime)(hP:P.absNorm=p)(hpS:p∉S)
    (h4A:¬p∣(4*A).natAbs):
    ∃a' b':ℤ,∃w:𝓞 (E D),M∣a'-a ∧ M∣b'-b ∧
      (w:E D)=W D A B a' b'∧(w:E D)=η*(wstar:E D)∧
      Ideal.span ({w}:Set (𝓞 (E D)))=I*P∧G A B C a' b'≠0 ∧
      p∣(G A B C a' b').natAbs∧¬p^2∣(G A B C a' b').natAbs∧
      (∀q:ℕ,q.Prime→q∉S→q∣(G A B C a' b').natAbs→q=p):=by
  let m:=4*A*D*M
  have hm:m≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hA) hD0) hM
  obtain ⟨u,v,z,r,hη,hA0,hB0⟩:=local_ray_fraction η m hm hLocal
  obtain ⟨w,t,hW,hP0,hT⟩:=same_prime_integral wstar I J P η u v 1 r z m hOld hEta hη hA0 (by simpa using hB0)
  have hField:(w:E D)=W D A B a b+(algebraMap ℤ (E D) m)*(t:E D):=by
    have H:=congrArg (algebraMap (𝓞 (E D)) (E D)) hT
    rw [map_sub,map_mul,map_intCast] at H
    change (w:E D)-(wstar:E D)=(m:E D)*(t:E D) at H
    rw [hw] at H
    change (w:E D)=W D A B a b+(m:E D)*(t:E D)
    linear_combination H
  obtain ⟨a',b',ha',hb',HW⟩:=ray_lattice D A B a b M (t:E D) (RingOfIntegers.isIntegral_coe t)
  have hWW:(w:E D)=W D A B a' b':=by rw [hField,HW]
  have hGN:G A B C a' b'≠0:=by
    intro H
    have HH:=actual_algebra_norm D A B C a' b' hD
    rw [H,mul_zero,Int.cast_zero,←hWW,hW,map_mul] at HH
    exact mul_ne_zero (Algebra.norm_ne_zero_iff.mpr hη0)
      (Algebra.norm_ne_zero_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hw0)) HH
  have HpI:¬p∣I.absNorm:=fun h=>hpS (hI p hp h)
  obtain ⟨hGp,hG2⟩:=selected_ideal D A B C a' b' hD w hWW I P hP0 p hp hP HpI h4A
  refine ⟨a',b',w,ha',hb',hWW,hW,hP0,hGN,hGp,hG2,?_⟩
  intro q hq hqS hqG
  by_contra hne
  exact no_other_prime D A B C a' b' hD w hWW I P hP0 p q hq hp hP
    (fun h=>hqS (hI q hq h)) hne hqG
#print axioms W_integral
#print axioms W_nonzero
#print axioms prepare_lattice_ideal
#print axioms reconstruct_lattice
end D5RayActualNormReconstruct

