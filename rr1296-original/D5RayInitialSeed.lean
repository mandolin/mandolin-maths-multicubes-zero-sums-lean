import D5RaySourceModulus
namespace D5RayInitialSeed
open NumberField D5RayIntegerCoset D5RaySourceModulus D5RayNormLattice D5RayIntegralLattice D5RayActualNormReconstruct D5RayRationalCoordinate
open scoped NumberField
/-- In the split case the two ray-class requests are prepared from the
very same initial original a,b, with the same integer modulus. Both
actual old coordinates are nonzero since their product is 4*A*G. -/
theorem split_initial (A B C s D sd:ℤ)(hA:A≠0)(hD:D=B^2-4*A*C)(hs:D=s^2)
    (S:Finset ℕ)(e:ℕ→ℕ)(ar br:ℕ→ℤ)(hS:∀p∈S,p.Prime)
    (hBase:∀p:ℕ,p.Prime→p∣(6*A*D*sd).natAbs→p∈S):
    ∃a b:ℤ,a≠0∧G A B C a b≠0∧
      (∀q∈S,((q^e q:ℕ):ℤ)∣a-ar q)∧(∀q∈S,((q^e q:ℕ):ℤ)∣b-br q)∧
      ∀ε:Bool, let old:= 2*A*a+(B+(if ε then s else -s))*b
      ∃I J:Ideal (𝓞 ℚ),
        Ideal.span ({Rat.ringOfIntegersEquiv.symm old}:Set (𝓞 ℚ))=I*J∧
        I≠⊥∧(∀p:ℕ,p.Prime→p∣I.absNorm→p∈S)∧(∀p:ℕ,p.Prime→p∈S→¬p∣J.absNorm)∧
        IsCoprime J (Ideal.span {((4*A*s*(modulus S e:ℤ):ℤ):𝓞 ℚ)}):=by
  obtain ⟨a,b,ha,hG,haB,hbB⟩:=initial_boxes A B C hA S e ar br hS
  have H:=split_norm A B C s a b (hs.symm.trans hD)
  have HN:(2*A*a+(B+s)*b)*(2*A*a+(B-s)*b)≠0:=by
    rw [H]
    exact mul_ne_zero (mul_ne_zero (by decide) hA) hG
  refine ⟨a,b,ha,hG,haB,hbB,?_⟩
  intro ε
  have hM:∀p:ℕ,p.Prime→p∣(4*A*s*(modulus S e:ℤ)).natAbs→p∈S:=
    split_modulus_supported A D s sd hs S e hS hBase
  cases ε
  · have H0:2*A*a+(B+ -s)*b≠0:=by simpa [sub_eq_add_neg] using (mul_ne_zero_iff.1 HN).2
    exact prepare_coordinate _ _ H0 S hM
  · exact prepare_coordinate _ _ (mul_ne_zero_iff.1 HN).1 S hM
variable (D:ℤ)[Fact (∀r:ℚ,r^2≠(D:ℚ)+0*r)]
local instance : NumberField (E D) where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance
/-- Nonsplit initial same original pair, exact requested finite boxes
and actual old ideal factor split before the one ray prime is chosen. -/
theorem nonsplit_initial (A B C sd:ℤ)(hA:A≠0)(hD:D=B^2-4*A*C)
    (S:Finset ℕ)(e:ℕ→ℕ)(ar br:ℕ→ℤ)(hS:∀p∈S,p.Prime)
    (hBase:∀p:ℕ,p.Prime→p∣(6*A*D*sd).natAbs→p∈S):
    ∃a b:ℤ,a≠0∧G A B C a b≠0∧
      (∀q∈S,((q^e q:ℕ):ℤ)∣a-ar q)∧(∀q∈S,((q^e q:ℕ):ℤ)∣b-br q)∧
      ∃wstar:𝓞 (E D),∃I J:Ideal (𝓞 (E D)),
        (wstar:E D)=W D A B a b∧wstar≠0∧
        Ideal.span ({wstar}:Set (𝓞 (E D)))=I*J∧
        (∀p:ℕ,p.Prime→p∣I.absNorm→p∈S)∧(∀p:ℕ,p.Prime→p∈S→¬p∣J.absNorm)∧
        IsCoprime J (Ideal.span {((4*A*D*(modulus S e:ℤ):ℤ):𝓞 (E D))}):=by
  obtain ⟨a,b,ha,hG,haB,hbB⟩:=initial_boxes A B C hA S e ar br hS
  exact ⟨a,b,ha,hG,haB,hbB,prepare_lattice_ideal D A B C a b (modulus S e:ℤ) S hD hA hG
    (nonsplit_modulus_supported A D sd S e hS hBase)⟩
#print axioms split_initial
#print axioms nonsplit_initial
end D5RayInitialSeed
