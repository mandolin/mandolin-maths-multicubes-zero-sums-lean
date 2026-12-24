import RR1296D4B2Actual137FourPointCompletion
import D6CleanActualStartupValues
import D6CleanActualIntegerNu
namespace RR1296D4B2ActualSameQStartupBase
open RR1296D4B2ActualSameQNuSpecialized RR1296D4B2ActualSpecialURead RR1296D4B2ActualSpecialWRootTape RR1296D4B2ActualNuResidue RR1296D4B2ActualSameQRead RR1296D4B2ActualResidueChiBinding RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualPiOrderMul AtlasD6OrderBridge AtlasD6ActualIntegerNu AtlasD6ActualStartupUnit AtlasD6ActualStartupValues AtlasD6ActualSpectrumPair AtlasD6ActualSixNu AtlasD6PhysicalPairLaw AtlasSixBridge AtlasMaskTensor AtlasEmbed AtlasD6NuCombine AtlasRaw137 AtlasCofSpectral D6Tag1DnormActual AtlasIntegralBasis Module Matrix RR1296D4B2ActualSpectralWitness
open scoped BigOperators

def uVec:Fin 6→ℤ:=![0,0,-1,0,0,-1]
def iVec:Fin 6→ℤ:=![1,0,0,1,0,0]
lemma actual_uVec:u=intEnc uVec:=by
 unfold u intEnc;congr 1;funext i;fin_cases i <;> decide +kernel
lemma actual_iVec:ii=intEnc iVec:=by
 unfold ii intEnc;congr 1;funext i;fin_cases i <;> decide +kernel
lemma actual_start_scalar_center (v:Fin 6→ℤ)(A:TapeInt):
 intEnc v • centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j))=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (newMul v (A j))) := by rw [center_mul_scalar];simp only [intEnc_mul]
lemma actual_start_scalar_eval {O:Type*}[CommRing O](p:O)(hp:p^6+2*p^3+2=0)(z:Fin 4→O)(v:Fin 6→ℤ)(A:TapeInt):
 centerEval p z (fun j=>newMul v (A j))=piEval p v*centerEval p z A:=by
 unfold centerEval;simp_rw [piEval_newMul p hp,mul_assoc];rw [Finset.mul_sum]
lemma actual_uVec_eval {O:Type*}[CommRing O](p:O):piEval p uVec= -p^2-p^5:=by simp [piEval,uVec,Fin.sum_univ_succ];ring
lemma actual_iVec_eval {O:Type*}[CommRing O](p:O):piEval p iVec=1+p^3:=by simp [piEval,iVec,Fin.sum_univ_succ]
variable {O S K:Type*}[CommRing O][CommRing S][Field K][Algebra K S]
lemma actual_same_q_startup_base (v:Fin 137→ℤ)(A:TapeInt)(hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs)
 (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (hz:∀j,z j^2=z j+sigmaInt v j)(h6:(6:K)≠0)(ev:S→ₐ[K]K)(E:S)(scale:K)
 (hE:ev E=1)(heig:∀s:S,s*E=algebraMap K S (ev s)*E)(hβ:ev (f (centerEval p z (UInteger v)))=0)
 (hC:f (centerEval p z A)=algebraMap K S scale*E)(hs:scale≠0):
 ∃ lam:K,∃ n nu ni:ℤ,lam≠0 ∧ b v=(n:ℚ) ∧ bU v=(nu:ℚ) ∧ bI v=(ni:ℚ) ∧ (n:K)=lam ∧
 (nu:K)=lam*ev (f (-p^2-p^5)) ∧ (ni:K)=lam*ev (f (1+p^3)) := by
 let AA:=f (centerEval p z (newA v))
 have Hβ:ev (1+AA)=0:=by unfold AA; rw [actual_UInteger_eval v hg hl hf p hp z hz,map_add,map_one] at hβ;exact hβ
 obtain ⟨hLam,Hread⟩:=actual_read_common_scale ev (residueChi Bq) E (f (centerEval p z A)) AA scale heig Hβ hC hs (residueChi_eigen Bq ev E hE heig h6)
 obtain ⟨n,hn,hnq⟩:=actual_nu_modq v A (-newA v) hA f B Bq hB p z hP hp hz h6
 rw [centerEval_neg,map_neg f] at hnq
 have H0:=Hread 1
 simp only [mul_one,map_one] at H0
 have Hn:b v=(n:ℚ):=by unfold b;rw [actual_w0_centered v hg hl hf];exact hn
 have Hr (V:Fin 6→ℤ):∃ m:ℤ,16*Nu v (intEnc V • w0 v)=(m:ℚ) ∧ (m:K)=(scale*residueChi Bq E)*ev (f (piEval p V)):=by
  rw [actual_w0_centered v hg hl hf,actual_start_scalar_center]
  obtain ⟨m,hm,hmq⟩:=actual_nu_modq v A (fun j=>newMul V ((-newA v) j)) hA f B Bq hB p z hP hp hz h6
  rw [actual_start_scalar_eval p hp z V (-newA v),centerEval_neg,map_mul f,map_neg f] at hmq
  refine ⟨m,hm,?_⟩
  rw [mul_comm (f (piEval p V)) _] at hmq
  exact hmq.trans (Hread (f (piEval p V)))
 obtain ⟨nu,hnu,hnuq⟩:=Hr uVec
 obtain ⟨ni,hni,hniq⟩:=Hr iVec
 refine ⟨scale*residueChi Bq E,n,nu,ni,hLam,Hn,?_,?_,hnq.trans H0,?_,?_⟩
 · unfold bU;rw [actual_uVec];exact hnu
 · unfold bI;rw [actual_iVec];exact hni
 · rwa [actual_uVec_eval] at hnuq
 · rwa [actual_iVec_eval] at hniq
#print axioms actual_same_q_startup_base
end RR1296D4B2ActualSameQStartupBase

