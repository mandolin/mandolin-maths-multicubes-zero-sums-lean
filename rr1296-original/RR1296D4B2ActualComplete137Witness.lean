import RR1296D4B2ActualRawWitnessReadback
namespace RR1296D4B2ActualComplete137Witness
open AtlasEmbed AtlasRaw137 AtlasIntegralBasis AtlasCofSpectral RR1296D4B2ActualPiOrderBasis RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiPrincipalRow RR1296D4B2ActualRawWitnessCompleteStart RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualRawStartupPrincipalSupply RR1296D4B2ActualRawWitnessReadback RR1296D4B2ActualCenteredOrderMul D6Tag1DnormActual GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness Module Matrix
variable {O T:Type*}[CommRing O][CommRing T][IsDomain T][CharZero T]
lemma actual_complete137_witness (r:ℕ)[Fact r.Prime](hr4:IsCoprime 4 (r:ℤ))
 (B0:Basis (Fin 6) ℤ O)(p:O)(hB0:∀i,B0 i=p^i.val)(hp:p^6+2*p^3+2=0)
 (x:Fin 6→ℤ)(hx:Algebra.norm ℤ (piEval p x)=(r:ℤ))(ev:O→+*ZMod r)(hker:∀u,ev u=0→∃y,u=piEval p x*y)
 (B1:Basis (Fin 16×Fin 6) ℤ T)(P:T)(z:Fin 4→T)(hB1:∀i,B1 i=P^i.2.val*centerMon z i.1)
 (hpU:P^6+2*P^3+2=0)(d t0 m A B b C:Fin 4→ℤ)(hterm:∀j,2*m j-1=t0 j)
 (hzU:∀j,4*(z j^2-z j)+1=(d j:T))(evU:T→+*ZMod r)(hpEq:ev p=evU P)(hzEq:∀j,evU (z j)=(m j:ZMod r))
 (β:T)(hβr:evU β=0)
 (hB:∀j,B j=d j*(b j)^2)(hcurve:∀j,(C j)^2=(A j)^3+blockKappa j*(B j)^3)
 (hcop:∀j,IsCoprime (A j) (B j))(h6:∀j,(6:ℤ)∣B j)(hd8:∀j,(8:ℤ)∣d j-1)(hrt:∀j,(r:ℤ)∣d j-(t0 j)^2)(hrb:∀j,(r:ℤ)∣b j):
 ∃ w:Fin 137→ℤ,rInt w=(r:ℤ) ∧ gammaInt w=1 ∧ rhoInt w=rInt w*w 136 ∧ rawF (embed w) (exactStart (embed w)).r=fs ∧
 centerEval P z (UInteger w)=β ∧ ∀j:Fin 4,actualRawDelta (rInt w) w j=d j ∧ rInt w*rawBlock w j 2=A j*b j ∧ rawBlock w j 3=C j ∧ rInt w*rawBlock w j 4=d j*(b j)^3 := by
 have hr0:(r:ℤ)≠0:=by exact_mod_cast (Fact.out:r.Prime).ne_zero
 have hodd:∀j,Odd (t0 j) := by intro j;refine ⟨m j-1,?_⟩;linear_combination -(hterm j)
 obtain ⟨phi,hphi⟩:=actual_source_primitive_gamma B0 p hB0 hp x r Fact.out hx
 obtain ⟨Z,hZ⟩:=actual_upper_beta_tape B1 P z hB1 β
 obtain ⟨v,hxv,hphiv,hAv,hvlast,hblk⟩:=actual_raw137_four_blocks (r:ℤ) hr0 hr4 d t0 A B b C hB hcurve hcop h6 hodd hd8 hrt hrb x phi Z 0
 have hX:=actual_witness_x v x hxv
 have hphiV:=actual_witness_phi v phi hphiv
 have hAvV:=actual_witness_a v Z hAv
 have hrv:rInt v=(r:ℤ):=by rw [rInt,hX,actual_newMat_norm B0 p hB0 hp,hx]
 have hgv:gammaInt v=1:=by rw [gammaInt,barInt,hphiV,hX];exact hphi
 have ht:∀j,tInput v j=m j:=by intro j;have H:2*tInput v j-1=t0 j:=(hblk j).1;have H2:=hterm j;omega
 have hdv:∀j,actualRawDelta (rInt v) v j=d j:=by intro j;rw [hrv];exact (hblk j).2.1
 have hzV:=actual_witness_center_eq v d z hdv hzU
 have hc:∀j,actualRawC (rInt v) v j=1:=by intro j;rw [hrv];exact (hblk j).2.2.2.2.2.1
 have hd:∀j,actualRawD1 (rInt v) v j=0:=by intro j;rw [hrv];exact (hblk j).2.2.2.2.2.2
 obtain ⟨w,hkeep,hrw,hgw,hlw,hfw,hUw⟩:=actual_raw_startup_principal_supply v r B0 p hB0 hp hrv (hrv ▸ hr0) hgv ev (by simpa [hX] using hker) P z evU hpU hzV hpEq (by simpa [ht] using hzEq) hc hd β (by simpa [hAvV] using hZ) hβr
 refine ⟨w,hrw,hgw,hlw,hfw,hUw,?_⟩
 intro j
 have H (i:Fin 7):rawBlock w j i=rawBlock v j i := hkeep _ (by change 12+7*j.val+i.val<136;omega)
 rw [hrw]
 simp only [actualRawDelta,H]
 obtain ⟨_,h1,h2,h3,h4,_,_⟩:=hblk j
 exact ⟨h1,h2,h3,h4⟩
#print axioms actual_complete137_witness
end RR1296D4B2ActualComplete137Witness

