import RR1296D4B2ActualCofPointIntegers
namespace RR1296D4B2ActualFourPointRecovery
open RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualSameQNuSpecialized RR1296D4B2ActualPointReverse RR1296D4B2ActualSpecialWRootTape AtlasD6ActualSpectrumPair AtlasD6ActualSixNu AtlasD6PhysicalPairLaw AtlasSixBridge AtlasMaskTensor AtlasEmbed AtlasD6NuCombine AtlasRaw137 AtlasCofSpectral D6Tag1DnormActual Module GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness RR1296D4B2ActualCenteredOrderMul
variable {O S K:Type*}[CommRing O][CommRing S][Field K][Algebra K S]
def castPoint (x:ℤ×ℤ×ℤ):K×K×K := ((x.1:K),(x.2.1:K),(x.2.2:K))
lemma integerPoint_residue (v:Fin 137→ℤ)(j:Fin 4)(m n:ℤ)(a b d c t lam:K)
 (hp:((rInt v*v (blockIdx j 2):ℤ):K)=a*b)(hy:(v (blockIdx j 3):K)=c)(hz:((rInt v*v (blockIdx j 4):ℤ):K)=d*b^3)
 (hm:(m:K)=lam*t)(hn:(n:K)=lam):castPoint (K:=K) (integerPoint v j m n)=(lam*(a*b*t),lam*c,lam*(d*b^3*t)) := by
 unfold castPoint integerPoint
 dsimp only
 simp only [Int.cast_mul] at hp hz ⊢
 rw [hm,hn,hy,hp,hz]
 apply Prod.ext <;> dsimp only <;> try ring
lemma actual_four_points (v:Fin 137→ℤ)(A:TapeInt)(hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs)
 (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (hz:∀j,z j^2=z j+sigmaInt v j)(h6:(6:K)≠0)(ev:S→ₐ[K]K)(E:S)(scale:K)
 (hE:ev E=1)(heig:∀s:S,s*E=algebraMap K S (ev s)*E)(hβ:ev (f (centerEval p z (UInteger v)))=0)
 (hC:f (centerEval p z A)=algebraMap K S scale*E)(hs:scale≠0)
 (a b d c:Fin 4→K)(hPj:∀j,((rInt v*v (blockIdx j 2):ℤ):K)=a j*b j)
 (hYj:∀j,(v (blockIdx j 3):K)=c j)(hZj:∀j,((rInt v*v (blockIdx j 4):ℤ):K)=d j*(b j)^3):
 ∃ (lam:K)(n:ℤ)(m:Fin 4→ℤ),lam≠0 ∧ ∀j:Fin 4,
 let Q:=integerPoint v j (m j) n
 actualPoint v j=(((Q.1:ℤ):ℚ),((Q.2.1:ℤ):ℚ),((Q.2.2:ℤ):ℚ)) ∧
 castPoint (K:=K) Q=(lam*(a j*b j*ev (f (2*z j-1))),lam*c j,lam*(d j*(b j)^3*ev (f (2*z j-1)))) := by
 obtain ⟨lam,n,m,hlam,hn,hnq,hm⟩:=actual_same_q_Nu v A hA hg hl hf f B Bq hB p z hP hp hz h6 ev E scale hE heig hβ hC hs
 refine ⟨lam,n,m,hlam,?_⟩
 intro j
 have Hn:16*Nu v (w1 v j)=(n:ℚ) := by rw [actual_w1_centered v j hg hl hf,←actual_w0_centered v hg hl hf];exact hn
 exact ⟨actual_point_integer v j (m j) n hf (hm j).1 Hn,integerPoint_residue v j (m j) n (a j) (b j) (d j) (c j) (ev (f (2*z j-1))) lam (hPj j) (hYj j) (hZj j) (hm j).2 hnq⟩
#print axioms actual_four_points
end RR1296D4B2ActualFourPointRecovery



