import RR1296D4B2ActualSelectedFieldRoots
import RR1296D4B2ActualNumberFieldBaseAndFour
namespace RR1296D4B2Actual137BaseFourCompletion
open RR1296D4B2ActualNumberFieldBaseAndFour AtlasD6ActualStartupValues NumberField RR1296D4B2ActualNumberFieldFourPoint RR1296D4B2ActualNumberFieldRoots RR1296D4B2ActualSelectedFieldRoots RR1296D4B2ActualComplete137Witness RR1296D4B2ActualRawWitnessReadback RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiBasis RR1296D4B2ActualNuCenterTrace RR1296D4B2ActualIdealQuotient RR1296D4B2ActualFourPointRecovery RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualCenteredOrderMul AtlasD6OrderBridge AtlasD6PhysicalPairLaw AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasD6NuCombine AtlasRaw137 AtlasCofSpectral D6Tag1DnormActual GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness Module Matrix
open scoped NumberField
variable {F O:Type*}[Field F][CharZero F][NumberField F][CommRing O]
variable (q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=𝓞 F) q)]
noncomputable local instance : Algebra (ZMod q) (qRing (O:=𝓞 F) q) := qRingAlgebra q
lemma actual_137_base_four_completion (r:ℕ)[Fact r.Prime](hr4:IsCoprime 4 (r:ℤ))
 (B0:Basis (Fin 6) ℤ O)(p0:O)(hB0:∀i,B0 i=p0^i.val)(hp0:p0^6+2*p0^3+2=0)
 (x:Fin 6→ℤ)(hx:Algebra.norm ℤ (piEval p0 x)=(r:ℤ))(ev:O→+*ZMod r)(hker:∀s,ev s=0→∃y,s=piEval p0 x*y)
 (B1:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(P:𝓞 F)(z:Fin 4→𝓞 F)(hB1:∀i,B1 i=P^i.2.val*centerMon z i.1)
 (u i:F)(hu:u^3=2)(hi:i^2= -1)(hpU:algebraMap (𝓞 F) F P=piRoot u i)
 (d t0 m A B b C:Fin 4→ℤ)(hterm:∀j,2*m j-1=t0 j)(hzU:∀j,4*(z j^2-z j)+1=(d j:𝓞 F))
 (evU:𝓞 F→+*ZMod r)(hpEq:ev p0=evU P)(hzEq:∀j,evU (z j)=(m j:ZMod r))
 (β:𝓞 F)(hβr:evU β=0)(hβ:β≠0)
 (hB:∀j,B j=d j*(b j)^2)(hcurve:∀j,(C j)^2=(A j)^3+blockKappa j*(B j)^3)
 (hcop:∀j,IsCoprime (A j) (B j))(h6B:∀j,(6:ℤ)∣B j)(hd8:∀j,(8:ℤ)∣d j-1)(hrt:∀j,(r:ℤ)∣d j-(t0 j)^2)(hrb:∀j,(r:ℤ)∣b j)
 (Q R:Ideal (𝓞 F))(hq:(q:𝓞 F)∈Q)(hrm:(r:𝓞 F)∈R)(hcr:IsCoprime (q:ℤ) (r:ℤ))
 (hQ:Nat.card (𝓞 F⧸Q)=q)(hR:Nat.card (𝓞 F⧸R)=r)(hprincipal:Q*R=Ideal.span ({β}:Set (𝓞 F)))
 (h6:(6:ZMod q)≠0)(evq:qRing (O:=𝓞 F) q→ₐ[ZMod q] ZMod q)(E:qRing (O:=𝓞 F) q)
 (hE:evq E=1)(heig:∀s,s*E=algebraMap (ZMod q) (qRing (O:=𝓞 F) q) (evq s)*E)
 (hkerq:∀x:𝓞 F,x∈Q↔evq (Ideal.Quotient.mk (qIdeal q) x)=0):
 ∃ v:Fin 137→ℤ,qphys v=(q:ℚ) ∧ rInt v=(r:ℤ) ∧ ∃ (lam:ZMod q)(n nu ni:ℤ)(mout:Fin 4→ℤ),lam≠0 ∧ AtlasD6ActualStartupValues.b v=(n:ℚ) ∧ bU v=(nu:ℚ) ∧ bI v=(ni:ℚ) ∧ (n:ZMod q)=lam ∧ 
 (nu:ZMod q)=lam*evq (Ideal.Quotient.mk (qIdeal q) (-P^2-P^5)) ∧ (ni:ZMod q)=lam*evq (Ideal.Quotient.mk (qIdeal q) (1+P^3)) ∧ ∀j:Fin 4,
 let Pt:=integerPoint v j (mout j) n
 actualPoint v j=(((Pt.1:ℤ):ℚ),((Pt.2.1:ℤ):ℚ),((Pt.2.2:ℤ):ℚ)) ∧
 castPoint (K:=ZMod q) Pt=(lam*((A j:ZMod q)*(b j:ZMod q)*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1))),lam*(C j:ZMod q),lam*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1)))) := by
 have hPpoly:=actual_integral_pi_polynomial u i hu hi P hpU
 obtain ⟨v,hrv,hgv,hlv,hfv,hUv,hblock⟩:=actual_complete137_witness r hr4 B0 p0 hB0 hp0 x hx ev hker B1 P z hB1 hPpoly d t0 m A B b C hterm hzU evU hpEq hzEq β hβr hB hcurve hcop h6B hd8 hrt hrb
 have hzv:=actual_witness_center_eq v d z (fun j=>(hblock j).1) hzU
 let t:=actualSelectedT z
 have ht:=actualSelectedT_square v u i hu hi z hzv
 have hzt:=actualSelectedT_read z
 obtain ⟨T,hT⟩:=actual_Cphysical_int v
 have Hpre:Q*R=Ideal.span ({centerEval P z (UInteger v)}:Set (𝓞 F)):=by rw [hUv];exact hprincipal
 have Hnz:centerEval P z (UInteger v)≠0:=hUv ▸ hβ
 have hpj:∀j,((rInt v*v (blockIdx j 2):ℤ):ZMod q)=(A j:ZMod q)*(b j:ZMod q) := by intro j;simpa only [Int.cast_mul,rawBlock,blockIdx] using congrArg (fun x:ℤ=>(x:ZMod q)) ((hblock j).2.1 : rInt v*v (blockIdx j 2)=A j*b j)
 have hyj:∀j,(v (blockIdx j 3):ZMod q)=(C j:ZMod q):=by intro j;exact congrArg (fun x:ℤ=>(x:ZMod q)) ((hblock j).2.2.1 : v (blockIdx j 3)=C j)
 have hzj:∀j,((rInt v*v (blockIdx j 4):ℤ):ZMod q)=(d j:ZMod q)*(b j:ZMod q)^3 := by intro j;simpa only [Int.cast_mul,Int.cast_pow,rawBlock,blockIdx] using congrArg (fun x:ℤ=>(x:ZMod q)) ((hblock j).2.2.2 : rInt v*v (blockIdx j 4)=d j*(b j)^3)
 obtain ⟨hqv,HP⟩:=actual_numberfield_base_and_four_q q v u i hu hi t ht B1 P z hB1 hpU hzt r (Fact.out:r.Prime).pos hrv Q R hq hrm hcr hQ hR Hpre Hnz T hT hgv hlv hfv h6 evq E hE heig hkerq (fun j=>(A j:ZMod q)) (fun j=>(b j:ZMod q)) (fun j=>(d j:ZMod q)) (fun j=>(C j:ZMod q)) hpj hyj hzj
 exact ⟨v,hqv,hrv,HP⟩
#print axioms actual_137_base_four_completion
end RR1296D4B2Actual137BaseFourCompletion



