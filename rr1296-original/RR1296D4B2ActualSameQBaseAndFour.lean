import RR1296D4B2ActualSameQStartupBase
namespace RR1296D4B2ActualSameQBaseAndFour
open RR1296D4B2ActualSameQStartupBase RR1296D4B2ActualSameQNuSpecialized RR1296D4B2ActualFourPointRecovery RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualSpecialWRootTape RR1296D4B2ActualCenteredOrderMul AtlasD6ActualStartupValues AtlasD6ActualSpectrumPair AtlasD6ActualSixNu AtlasD6PhysicalPairLaw AtlasSixBridge AtlasMaskTensor AtlasEmbed AtlasD6NuCombine AtlasRaw137 AtlasCofSpectral D6Tag1DnormActual Module GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness
variable {O S K:Type*}[CommRing O][CommRing S][Field K][Algebra K S]
lemma actual_same_q_base_and_four (v:Fin 137→ℤ)(A:TapeInt)(hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs)
 (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (hz:∀j,z j^2=z j+sigmaInt v j)(h6:(6:K)≠0)(ev:S→ₐ[K]K)(E:S)(scale:K)
 (hE:ev E=1)(heig:∀s:S,s*E=algebraMap K S (ev s)*E)(hβ:ev (f (centerEval p z (UInteger v)))=0)
 (hC:f (centerEval p z A)=algebraMap K S scale*E)(hs:scale≠0)
 (a b' d c:Fin 4→K)(hPj:∀j,((rInt v*v (blockIdx j 2):ℤ):K)=a j*b' j)
 (hYj:∀j,(v (blockIdx j 3):K)=c j)(hZj:∀j,((rInt v*v (blockIdx j 4):ℤ):K)=d j*(b' j)^3):
 ∃ lam:K,∃ n nu ni:ℤ,∃ m:Fin 4→ℤ,lam≠0 ∧ b v=(n:ℚ) ∧ bU v=(nu:ℚ) ∧ bI v=(ni:ℚ) ∧ (n:K)=lam ∧
 (nu:K)=lam*ev (f (-p^2-p^5)) ∧ (ni:K)=lam*ev (f (1+p^3)) ∧ ∀j:Fin 4,
 let Q:=integerPoint v j (m j) n
 actualPoint v j=(((Q.1:ℤ):ℚ),((Q.2.1:ℤ):ℚ),((Q.2.2:ℤ):ℚ)) ∧
 castPoint (K:=K) Q=(lam*(a j*b' j*ev (f (2*z j-1))),lam*c j,lam*(d j*(b' j)^3*ev (f (2*z j-1)))) := by
 obtain ⟨lam,n,nu,ni,hlam,Hb,Hbu,Hbi,Hn,Hnu,Hni⟩:=actual_same_q_startup_base v A hA hg hl hf f B Bq hB p z hP hp hz h6 ev E scale hE heig hβ hC hs
 obtain ⟨lam',n',m,_,hn',hnq,hm⟩:=actual_same_q_Nu v A hA hg hl hf f B Bq hB p z hP hp hz h6 ev E scale hE heig hβ hC hs
 have E1:(n:ℚ)=(n':ℚ):=Hb.symm.trans (show b v=(n':ℚ) from hn')
 have En:n=n':=by exact_mod_cast E1
 have Elam:lam'=lam:=hnq.symm.trans (by rw [←En];exact Hn)
 subst n';subst lam'
 refine ⟨lam,n,nu,ni,m,hlam,Hb,Hbu,Hbi,Hn,Hnu,Hni,?_⟩
 intro j
 have Hn1:16*Nu v (w1 v j)=(n:ℚ):=by rw [actual_w1_centered v j hg hl hf,←actual_w0_centered v hg hl hf];exact hn'
 exact ⟨actual_point_integer v j (m j) n hf (hm j).1 Hn1,integerPoint_residue v j (m j) n (a j) (b' j) (d j) (c j) (ev (f (2*z j-1))) lam (hPj j) (hYj j) (hZj j) (hm j).2 Hn⟩
#print axioms actual_same_q_base_and_four
end RR1296D4B2ActualSameQBaseAndFour
