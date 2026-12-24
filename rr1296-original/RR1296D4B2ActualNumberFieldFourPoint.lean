import RR1296D4B2ActualNumberFieldPrincipal
import RR1296D4B2ActualFourPointPrincipal
import RR1296D4B2ActualIdealQuotient
namespace RR1296D4B2ActualNumberFieldFourPoint
open NumberField RR1296D4B2ActualNumberFieldPrincipal RR1296D4B2ActualNumberFieldRoots RR1296D4B2ActualFourPointPrincipal RR1296D4B2ActualFourPointRecovery RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualIdealQuotient RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualIntegralAdjUnique RR1296D4B2ActualPiBasis AtlasD6OrderBridge AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasD6NuCombine AtlasRaw137 AtlasD6PhysicalPairLaw AtlasCofSpectral D6Tag1DnormActual Module Matrix GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness
open scoped NumberField
variable {F:Type*}[Field F][CharZero F][NumberField F]
variable (q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=𝓞 F) q)]
noncomputable local instance : Algebra (ZMod q) (qRing (O:=𝓞 F) q) := qRingAlgebra q
lemma actual_numberfield_four_point_q (v:Fin 137→ℤ)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi ((normInputs (embed v)).2.1 k))
 (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(p:𝓞 F)(z:Fin 4→𝓞 F)(hB:∀j,B j=p^j.2.val*centerMon z j.1)
 (hp:algebraMap (𝓞 F) F p=piRoot u i)(hz:∀j,algebraMap (𝓞 F) F (z j)=(1+t j.val)/2)
 (r:ℕ)(hr0:0<r)(hr:rInt v=(r:ℤ))(Q R:Ideal (𝓞 F))(hq:(q:𝓞 F)∈Q)(hrm:(r:𝓞 F)∈R)(hcr:IsCoprime (q:ℤ) (r:ℤ))
 (hQ:Nat.card (𝓞 F⧸Q)=q)(hR:Nat.card (𝓞 F⧸R)=r)
 (hprincipal:Q*R=Ideal.span ({centerEval p z (UInteger v)}:Set (𝓞 F)))
 (hβ: centerEval p z (UInteger v)≠0)(A:TapeInt)
 (hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs)
 (h6:(6:ZMod q)≠0)(ev:qRing (O:=𝓞 F) q→ₐ[ZMod q] ZMod q)(E:qRing (O:=𝓞 F) q)
 (hE:ev E=1)(heig:∀s,s*E=algebraMap (ZMod q) (qRing (O:=𝓞 F) q) (ev s)*E)
 (hker:∀x:𝓞 F,x∈Q↔ev (Ideal.Quotient.mk (qIdeal q) x)=0)
 (a b d c:Fin 4→ZMod q)(hPj:∀j,((rInt v*v (blockIdx j 2):ℤ):ZMod q)=a j*b j)
 (hYj:∀j,(v (blockIdx j 3):ZMod q)=c j)(hZj:∀j,((rInt v*v (blockIdx j 4):ℤ):ZMod q)=d j*(b j)^3):
 qphys v=(q:ℚ) ∧ ∃ (lam:ZMod q)(n:ℤ)(m:Fin 4→ℤ),lam≠0 ∧ ∀j:Fin 4,
 let P:=integerPoint v j (m j) n
 actualPoint v j=(((P.1:ℤ):ℚ),((P.2.1:ℤ):ℚ),((P.2.2:ℤ):ℚ)) ∧
 castPoint (K:=ZMod q) P=(lam*(a j*b j*ev (Ideal.Quotient.mk (qIdeal q) (2*z j-1))),lam*c j,lam*(d j*(b j)^3*ev (Ideal.Quotient.mk (qIdeal q) (2*z j-1)))) := by
 obtain ⟨Hq,HC⟩:=actual_numberfield_q_adjugate v u i hu hi t ht B p z hB hp hz q r (Fact.out : q.Prime).pos hr0 hr Q R hq hrm hcr hQ hR hprincipal hβ A hA
 refine ⟨Hq,?_⟩
 apply actual_four_points_principal q v A hA hg hl hf (Ideal.Quotient.mk (qIdeal q)) B (qRingBasis q B) (fun j=>(qRingBasis_apply q B j).symm) p z hB (actual_integral_pi_polynomial u i hu hi p hp) (actual_integral_center_polynomial v u i hu hi t ht z hz) h6 ev E hE heig HC Ideal.Quotient.mk_surjective
 · rw [map_natCast];exact qRing_q_zero q
 · simpa only [hr] using hcr
 · exact hker
 · simpa only [hr,Int.cast_natCast] using hrm
 · exact hprincipal
 · exact hPj
 · exact hYj
 · exact hZj
#print axioms actual_numberfield_four_point_q
end RR1296D4B2ActualNumberFieldFourPoint

