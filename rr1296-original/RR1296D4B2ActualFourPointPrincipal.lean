import RR1296D4B2ActualFourPointRecovery
import RR1296D4B2ActualCofactorResidueScale
namespace RR1296D4B2ActualFourPointPrincipal
open RR1296D4B2ActualFourPointRecovery RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualCofactorResidueScale RR1296D4B2ActualSameQIdealKernel RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualIntegralAdjUnique AtlasSixBridge AtlasMaskTensor AtlasD6NuCombine AtlasEmbed AtlasRaw137 AtlasCofSpectral D6Tag1DnormActual Module Matrix GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness
variable {O S:Type*}[CommRing O][CommRing S]
variable (q:ℕ)[Fact q.Prime][Algebra (ZMod q) S]
lemma principal_range_actual (r:ℤ)(f:O→+*S)(ev:S→ₐ[ZMod q] ZMod q)(h_f:Function.Surjective f)(hq:f (q:O)=0)(hcr:IsCoprime (q:ℤ) r)
 (Q R:Ideal O)(hQ:∀x:O,x∈Q↔ev (f x)=0)(hr:(r:O)∈R)(β:O)(hprincipal:Q*R=Ideal.span ({β}:Set O)):
 ∀x:S,ev x=0↔∃y:S,x=f β*y := by
 exact actual_beta_eval_kernel (q:ℤ) r f ev.toRingHom h_f (by simpa using hq) hcr Q R hQ hr β hprincipal
lemma actual_four_points_principal (v:Fin 137→ℤ)(A:TapeInt)(hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs)
 (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) (ZMod q) S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (hz:∀j,z j^2=z j+sigmaInt v j)(h6:(6:ZMod q)≠0)(ev:S→ₐ[ZMod q] ZMod q)(E:S)
 (hE:ev E=1)(heig:∀s:S,s*E=algebraMap (ZMod q) S (ev s)*E)
 (hCInt:B.equivFun (centerEval p z A)=(mulMat B (centerEval p z (UInteger v))).adjugate *ᵥ B.equivFun 1)
 (h_f:Function.Surjective f)(hq:f (q:O)=0)(hcr:IsCoprime (q:ℤ) (rInt v))
 (Q R:Ideal O)(hQ:∀x:O,x∈Q↔ev (f x)=0)(hr:(rInt v:O)∈R)
 (hprincipal:Q*R=Ideal.span ({centerEval p z (UInteger v)}:Set O))
 (a b d c:Fin 4→ZMod q)(hPj:∀j,((rInt v*v (blockIdx j 2):ℤ):ZMod q)=a j*b j)
 (hYj:∀j,(v (blockIdx j 3):ZMod q)=c j)(hZj:∀j,((rInt v*v (blockIdx j 4):ℤ):ZMod q)=d j*(b j)^3):
 ∃ (lam:ZMod q)(n:ℤ)(m:Fin 4→ℤ),lam≠0 ∧ ∀j:Fin 4,
 let P:=integerPoint v j (m j) n
 actualPoint v j=(((P.1:ℤ):ℚ),((P.2.1:ℤ):ℚ),((P.2.2:ℤ):ℚ)) ∧
 castPoint (K:=ZMod q) P=(lam*(a j*b j*ev (f (2*z j-1))),lam*c j,lam*(d j*(b j)^3*ev (f (2*z j-1)))) := by
 have H:=principal_range_actual q (rInt v) f ev h_f hq hcr Q R hQ hr (centerEval p z (UInteger v)) hprincipal
 have Hβ:ev (f (centerEval p z (UInteger v)))=0 := (H _).2 ⟨1,by simp⟩
 obtain ⟨scale,hs,hC⟩:=actual_C_residue_scale f B Bq hB p z hP hp (sigmaInt v) hz (UInteger v) A hCInt ev E hE heig H h6
 exact actual_four_points v A hA hg hl hf f B Bq hB p z hP hp hz h6 ev E scale hE heig Hβ hC hs a b d c hPj hYj hZj
#print axioms actual_four_points_principal
end RR1296D4B2ActualFourPointPrincipal
