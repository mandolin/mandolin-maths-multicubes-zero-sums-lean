import D5RayRationalCoordinate
namespace D5RaySelectedCoordinate
open NumberField D5RayPrincipalCorrection D5RayLocalCongruence D5RayRationalCoordinate D5RayActualGroup D5RayFixedClassPrime D5RayDegreeOnePrime Polynomial
open scoped NumberField nonZeroDivisors
attribute [local instance] Ideal.Quotient.field
variable {U R L:Type*}[Field U][CharZero U][Field R][Field L][NumberField L]
  [Algebra ℚ U][Algebra ℚ R][Algebra ℚ L][Algebra U L][Algebra R L]
  [IsScalarTower ℚ U L][IsScalarTower ℚ R L][Normal ℚ U][Normal ℚ R][Normal ℚ L]
/-- One actual split integer coordinate, using one selected degree-one
prime from its OWN prepared ray class. The coordinate's exact absolute
norm and original residue square come from that same prime. This can
be applied twice with distinct fresh primes and a common box modulus. -/
theorem selected_coordinate (old m sn sd:ℤ)(hm:m≠0)(hsd:sd≠0)
    (I J:Ideal (𝓞 ℚ))(hI:I≠⊥)(hOld:Ideal.span ({Rat.ringOfIntegersEquiv.symm old}:Set (𝓞 ℚ))=I*J)
    (data:Data ℚ U)(ray:Aut ℚ R)(w:Prepared (L:=L) data ray)
    (hc:data.c=(-4:ℚ)/3)(hs:data.s=(sn:ℚ)/(sd:ℚ))
    (g:Aut ℚ L)(Q:Ideal (𝓞 L))[Q.IsMaximal][(Q.under (𝓞 ℚ)).IsMaximal]
    (p:ℕ)(hp:p.Prime)(hNorm:(Q.under (𝓞 ℚ)).absNorm=p)
    (hn:¬(p:ℤ)∣w.n)(h3:¬(p:ℤ)∣3)(hsdP:¬(p:ℤ)∣sd)
    (Hf:(RingOfIntegers.mapAlgHom (k:=ℚ) (g*w.k*g⁻¹)).IsArithFrobAt Q)
    (hArtin:(AlgEquiv.restrictNormalHom R) (g*w.k*g⁻¹)=ray→
      ∃η:ℚ,FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ η*(J:FI (K:=ℚ))=
        ((Q.under (𝓞 ℚ)):FI (K:=ℚ)) ∧
      (∀P:Ideal (𝓞 ℚ),∀hP:P.IsMaximal,(m:𝓞 ℚ)∈P→
        letI : P.IsMaximal:=hP
        ∃u:Localization.AtPrime P,localToField P u=(η-1)/(m:ℚ))):
    letI : Fact p.Prime:=⟨hp⟩
    ∃x:ℤ,x≠0∧m∣x-old∧x.natAbs=I.absNorm*p∧
      ∃v:AdjoinRoot (C (4:ZMod p)*X^3+1),IsUnit v∧v^2=
        AdjoinRoot.mk (C (4:ZMod p)*X^3+1) (C (-4/3:ZMod p)*(C ((sn:ZMod p)/(sd:ZMod p))-X)):=by
  letI : Fact p.Prime:=⟨hp⟩
  have hc':data.c=((-4:ℤ):ℚ)/((3:ℤ):ℚ):=by simpa using hc
  obtain ⟨HR,v,hu,hSq⟩:=degree_one_rational_square data ray w (-4) 3 sn sd (by decide) hsd hc' hs g Q p hp hNorm hn h3 hsdP Hf
  obtain ⟨η,hEta,hLocal⟩:=hArtin HR
  obtain ⟨x,hx,hB,hN⟩:=corrected_coordinate old m hm I J _ hI hOld η hEta hLocal p hp hNorm
  exact ⟨x,hx,hB,hN,v,hu,by simpa using hSq⟩
#print axioms selected_coordinate
end D5RaySelectedCoordinate
