import D5RayActualNormReconstruct
import D5RayDegreeOnePrime
import D5RayIntegerCoset
import D5RayBadRatio
import D5RayOriginalMonic
namespace D5RayNonsplitFinish
open NumberField D5RayIntegralLattice D5RayNormLattice D5RayActualNormReconstruct D5RayPrincipalCorrection D5RayLocalCongruence D5RayFixedClassPrime D5RayDegreeOnePrime D5RayActualGroup D5RayBadRatio D5RayIntegerCoset D5RayOriginalMonic D5RaySelectionInterface
open scoped NumberField nonZeroDivisors
attribute [local instance] Ideal.Quotient.field
variable (D:ℤ)[Fact (∀r:ℚ,r^2≠(D:ℚ)+0*r)]
local instance : NumberField (E D) where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance
variable {U R L:Type*}[Field U][CharZero U][Field R][Field L][NumberField L]
  [Algebra (E D) U][Algebra (E D) R][Algebra (E D) L][Algebra U L][Algebra R L]
  [IsScalarTower (E D) U L][IsScalarTower (E D) R L][Normal (E D) U][Normal (E D) R][Normal (E D) L]
/-- Actual nonsplit fiveray conclusion from ONE selected degree-one
prime of the prepared Artin/Frobenius class. External reciprocity is
stated as the actual fractional principal correction of the selected
under-ideal relative to J, with actual local ray congruences. All remaining
steps are the same original pair, exact local boxes, squarefree prime,
actual full monic cubic square and finite bad-ratio avoidance. -/
theorem selected_finish (A B C a b sn sd:ℤ)(S:Finset ℕ)(e:ℕ→ℕ)(ar br:ℕ→ℤ)(bad:Finset ℚ)
    (hS:∀p∈S,p.Prime)(hD:D=B^2-4*A*C)(hA:A≠0)(hD0:D≠0)(hsd:sd≠0)
    (hBoxA:∀q∈S,((q^e q:ℕ):ℤ)∣a-ar q)(hBoxB:∀q∈S,((q^e q:ℕ):ℤ)∣b-br q)
    (wstar:𝓞 (E D))(hw:(wstar:E D)=W D A B a b)(hw0:wstar≠0)
    (I J:Ideal (𝓞 (E D)))(hOld:Ideal.span ({wstar}:Set (𝓞 (E D)))=I*J)
    (hI:∀p:ℕ,p.Prime→p∣I.absNorm→p∈S)
    (data:Data (E D) U)(ray:Aut (E D) R)(w:Prepared (L:=L) data ray)
    (hc:data.c=(-4:E D)/3)(hs:data.s=(sn:E D)/(sd:E D))
    (g:Aut (E D) L)(Q:Ideal (𝓞 L))[Q.IsMaximal][(Q.under (𝓞 (E D))).IsMaximal]
    (p:ℕ)(hp:p.Prime)(hNorm:(Q.under (𝓞 (E D))).absNorm=p)
    (hn:¬(p:ℤ)∣w.n)(h3:¬(p:ℤ)∣3)(hsdP:¬(p:ℤ)∣sd)
    (hpS:p∉S)(h4A:¬p∣(4*A).natAbs)(hEx:p∉excluded A B C bad)
    (Hf:(RingOfIntegers.mapAlgHom (k:=E D) (g*w.k*g⁻¹)).IsArithFrobAt Q)
    (hArtin:(AlgEquiv.restrictNormalHom R) (g*w.k*g⁻¹)=ray→
      ∃η:E D,η≠0∧FractionalIdeal.spanSingleton (𝓞 (E D))⁰ η*(J:FI (K:=E D))=
        ((Q.under (𝓞 (E D))):FI (K:=E D)) ∧
      (∀P:Ideal (𝓞 (E D)),∀hP:P.IsMaximal,
        ((4*A*D*(modulus S e:ℤ):ℤ):𝓞 (E D))∈P→
        letI : P.IsMaximal:=hP
        ∃u:Localization.AtPrime P,localToField P u=(η-1)/((4*A*D*(modulus S e:ℤ):ℤ):E D))):
    ∃a' b':ℤ,a'≠0∧G A B C a' b'≠0∧((b':ℚ)/a')∉bad∧
      (∀q∈S,((q^e q:ℕ):ℤ)∣a'-ar q)∧
      (∀q∈S,((q^e q:ℕ):ℤ)∣b'-br q)∧NewPrimeRay A B C a' b' sn sd S:=by
  letI : Fact p.Prime:=⟨hp⟩
  have hc':data.c=((-4:ℤ):E D)/((3:ℤ):E D):=by simpa using hc
  obtain ⟨HR,_,hu,hSq⟩:=degree_one_rational_square data ray w (-4) 3 sn sd (by decide) hsd hc' hs g Q p hp hNorm hn h3 hsdP Hf
  have Hsq:∃v:AdjoinRoot (Polynomial.C (4:ZMod p)*Polynomial.X^3+1),IsUnit v∧v^2=
    AdjoinRoot.mk (Polynomial.C (4:ZMod p)*Polynomial.X^3+1)
      (Polynomial.C (-4/3:ZMod p)*(Polynomial.C ((sn:ZMod p)/(sd:ZMod p))-Polynomial.X)):=by
    exact ⟨_,hu,by simpa using hSq⟩
  obtain ⟨η,hη,hEta,hLocal⟩:=hArtin HR
  let M:ℤ:=modulus S e
  have hM:M≠0:=by dsimp [M];exact_mod_cast modulus_ne_zero S e hS
  have hLoc:∀P:Ideal (𝓞 (E D)),P.IsMaximal→((4*A*D*M:ℤ):𝓞 (E D))∈P→
      ∃b z:𝓞 (E D),b∉P∧(z:E D)=(b:E D)*((η-1)/((4*A*D*M:ℤ):E D)):=by
    intro P hP hm
    letI : P.IsMaximal:=hP
    exact local_witness P _ (hLocal P hP hm)
  obtain ⟨a',b',w',ha',hb',_,_,_,hG,hpG,hp2,hUnique⟩:=
    reconstruct_lattice D A B C a b M S hD hA hD0 hM wstar hw hw0 I J _ hOld hI η hη hEta hLoc p hp hNorm hpS h4A
  obtain ⟨ha,hBad⟩:=avoids_bad A B C a' b' bad p hp hEx hG hpG hp2
  have H4:(4:ZMod p)≠0:=by
    intro H
    have H0:p∣(4:ℤ).natAbs:=cast_zero_to_div p 4 (by simpa using H)
    exact h4A (by rw [Int.natAbs_mul];exact dvd_mul_of_dvd_left H0 _)
  have hN:=single_prime_interface A B C a' b' sn sd S p hp hp2 hUnique Hsq H4
  refine ⟨a',b',ha,hG,hBad,?_,?_,hN⟩
  · intro q hq
    have H:((q^e q:ℕ):ℤ)∣M:=by dsimp [M];exact_mod_cast modulus_dvd S e q hq
    have H0:=dvd_add (H.trans ha') (hBoxA q hq)
    rwa [sub_add_sub_cancel] at H0
  · intro q hq
    have H:((q^e q:ℕ):ℤ)∣M:=by dsimp [M];exact_mod_cast modulus_dvd S e q hq
    have H0:=dvd_add (H.trans hb') (hBoxB q hq)
    rwa [sub_add_sub_cancel] at H0
#print axioms selected_finish
end D5RayNonsplitFinish
