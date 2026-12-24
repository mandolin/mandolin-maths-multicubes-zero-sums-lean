import RR1296D4B2ActualSpecialURead
import RR1296D4B2ActualNuResidue
import RR1296D4B2ActualSameQRead
namespace RR1296D4B2ActualSameQNuSpecialized
open RR1296D4B2ActualSpecialURead RR1296D4B2ActualSpecialWRootTape RR1296D4B2ActualNuResidue RR1296D4B2ActualResidueChiBinding RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualSameQRead AtlasD6ActualSpectrumPair AtlasD6ActualSixNu AtlasD6PhysicalPairLaw AtlasSixBridge AtlasMaskTensor AtlasEmbed AtlasRaw137 AtlasCofSpectral AtlasD6NuCombine D6Tag1DnormActual Module GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness
variable {O S K:Type*}[CommRing O][CommRing S][Field K][Algebra K S]
lemma actual_same_q_Nu (v:Fin 137→ℤ)(A:TapeInt)(hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs)
 (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (hz:∀j,z j^2=z j+sigmaInt v j)(h6:(6:K)≠0)(ev:S→ₐ[K]K)(E:S)(scale:K)
 (hE:ev E=1)(heig:∀s:S,s*E=algebraMap K S (ev s)*E)(hβ:ev (f (centerEval p z (UInteger v)))=0)
 (hC:f (centerEval p z A)=algebraMap K S scale*E)(hs:scale≠0):
 ∃ (lam:K)(n:ℤ)(m:Fin 4→ℤ),lam≠0 ∧ 16*Nu v (w0 v)=(n:ℚ) ∧ (n:K)=lam ∧
    ∀j:Fin 4,16*Nu v (tt v j (w1 v j))=(m j:ℚ) ∧ (m j:K)=lam*ev (f (2*z j-1)) := by
  let AA:=f (centerEval p z (newA v))
  have Hβ:ev (1+AA)=0 := by unfold AA; rw [actual_UInteger_eval v hg hl hf p hp z hz,map_add,map_one] at hβ; exact hβ
  obtain ⟨hlam,Hread⟩:=actual_read_common_scale ev (residueChi Bq) E (f (centerEval p z A)) AA scale heig Hβ hC hs (residueChi_eigen Bq ev E hE heig h6)
  obtain ⟨n,hn,hnq⟩:=actual_nu_modq v A (-newA v) hA f B Bq hB p z hP hp hz h6
  rw [centerEval_neg,map_neg f] at hnq
  have H0:=Hread 1
  simp only [mul_one,map_one] at H0
  have H0q:(n:K)=scale*residueChi Bq E := hnq.trans H0
  have Hm (j:Fin 4):∃ m:ℤ,16*Nu v (tt v j (w1 v j))=(m:ℚ) ∧ (m:K)=(scale*residueChi Bq E)*ev (f (2*z j-1)) := by
    rw [actual_w1_centered v j hg hl hf,actual_tt_centered]
    obtain ⟨m,hm,hmq⟩:=actual_nu_modq v A (centerConvInt (sigmaInt v) (rootInt j) (-newA v)) hA f B Bq hB p z hP hp hz h6
    rw [centerEval_mul p hp (sigmaInt v) z hz,actual_rootInt_eval,centerEval_neg,map_mul f,map_neg f] at hmq
    refine ⟨m,hm,?_⟩
    rw [mul_comm (f (2*z j-1)) _] at hmq
    exact hmq.trans (Hread (f (2*z j-1)))
  choose m hm using Hm
  refine ⟨scale*residueChi Bq E,n,m,hlam,?_,H0q,hm⟩
  rw [actual_w0_centered v hg hl hf];exact hn
#print axioms actual_same_q_Nu
end RR1296D4B2ActualSameQNuSpecialized



