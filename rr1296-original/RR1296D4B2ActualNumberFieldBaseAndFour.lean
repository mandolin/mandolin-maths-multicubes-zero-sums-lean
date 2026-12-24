import RR1296D4B2ActualNumberFieldPrincipal
import RR1296D4B2ActualSameQBaseAndFour
import RR1296D4B2ActualFourPointPrincipal
import RR1296D4B2ActualIdealQuotient
namespace RR1296D4B2ActualNumberFieldBaseAndFour
open RR1296D4B2ActualSameQBaseAndFour RR1296D4B2ActualCofactorResidueScale AtlasD6ActualStartupValues NumberField RR1296D4B2ActualNumberFieldPrincipal RR1296D4B2ActualNumberFieldRoots RR1296D4B2ActualFourPointPrincipal RR1296D4B2ActualFourPointRecovery RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualIdealQuotient RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualIntegralAdjUnique RR1296D4B2ActualPiBasis AtlasD6OrderBridge AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasD6NuCombine AtlasRaw137 AtlasD6PhysicalPairLaw AtlasCofSpectral D6Tag1DnormActual Module Matrix GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness
open scoped NumberField
variable {F:Type*}[Field F][CharZero F][NumberField F]
variable (q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=𝓞 F) q)]
noncomputable local instance : Algebra (ZMod q) (qRing (O:=𝓞 F) q) := qRingAlgebra q
lemma actual_numberfield_base_and_four_q (v:Fin 137→ℤ)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)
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
 (a b' d c:Fin 4→ZMod q)(hPj:∀j,((rInt v*v (blockIdx j 2):ℤ):ZMod q)=a j*b' j)
 (hYj:∀j,(v (blockIdx j 3):ZMod q)=c j)(hZj:∀j,((rInt v*v (blockIdx j 4):ℤ):ZMod q)=d j*(b' j)^3):
 qphys v=(q:ℚ) ∧ ∃ (lam:ZMod q)(n nu ni:ℤ)(m:Fin 4→ℤ),lam≠0 ∧ b v=(n:ℚ) ∧ bU v=(nu:ℚ) ∧ bI v=(ni:ℚ) ∧ (n:ZMod q)=lam ∧ 
 (nu:ZMod q)=lam*ev (Ideal.Quotient.mk (qIdeal q) (-p^2-p^5)) ∧ (ni:ZMod q)=lam*ev (Ideal.Quotient.mk (qIdeal q) (1+p^3)) ∧ ∀j:Fin 4,
 let P:=integerPoint v j (m j) n
 actualPoint v j=(((P.1:ℤ):ℚ),((P.2.1:ℤ):ℚ),((P.2.2:ℤ):ℚ)) ∧
 castPoint (K:=ZMod q) P=(lam*(a j*b' j*ev (Ideal.Quotient.mk (qIdeal q) (2*z j-1))),lam*c j,lam*(d j*(b' j)^3*ev (Ideal.Quotient.mk (qIdeal q) (2*z j-1)))) := by
 obtain ⟨Hq,HC⟩:=actual_numberfield_q_adjugate v u i hu hi t ht B p z hB hp hz q r (Fact.out : q.Prime).pos hr0 hr Q R hq hrm hcr hQ hR hprincipal hβ A hA
 refine ⟨Hq,?_⟩
 let f:=Ideal.Quotient.mk (qIdeal (O:=𝓞 F) q)
 let Bq:=qRingBasis q B
 have hBq:∀j,f (B j)=Bq j:=fun j=>(qRingBasis_apply q B j).symm
 have hpp:=actual_integral_pi_polynomial u i hu hi p hp
 have hzz:=actual_integral_center_polynomial v u i hu hi t ht z hz
 have hqz:f (q:𝓞 F)=0:=by unfold f;rw [map_natCast];exact qRing_q_zero q
 have hc':IsCoprime (q:ℤ) (rInt v):=by rw [hr];exact hcr
 have hr':(rInt v:𝓞 F)∈R:=by rw [hr,Int.cast_natCast];exact hrm
 have H:=principal_range_actual q (rInt v) f ev Ideal.Quotient.mk_surjective hqz hc' Q R hker hr' (centerEval p z (UInteger v)) hprincipal
 have Hβ:ev (f (centerEval p z (UInteger v)))=0:=(H _).2 ⟨1,by simp⟩
 obtain ⟨scale,hs,hC⟩:=actual_C_residue_scale f B Bq hBq p z hB hpp (sigmaInt v) hzz (UInteger v) A HC ev E hE heig H h6
 exact actual_same_q_base_and_four v A hA hg hl hf f B Bq hBq p z hB hpp hzz h6 ev E scale hE heig Hβ hC hs a b' d c hPj hYj hZj
#print axioms actual_numberfield_base_and_four_q
end RR1296D4B2ActualNumberFieldBaseAndFour
