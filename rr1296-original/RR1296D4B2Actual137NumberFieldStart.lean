import RR1296D4B2Actual137GeometryInput
import RR1296D4B2ActualNumberFieldBaseAndFour
namespace RR1296D4B2Actual137NumberFieldStart
open RR1296D4B2Actual137BaseFourCompletion RR1296D4B2Actual137StartResidues RR1296D4B2Actual137GeometryInput D6FormalActualPorts D6Tag1ActualProjective AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs RR1296D4B2ActualNumberFieldBaseAndFour AtlasD6ActualStartupValues NumberField RR1296D4B2ActualNumberFieldFourPoint RR1296D4B2ActualNumberFieldRoots RR1296D4B2ActualSelectedFieldRoots RR1296D4B2ActualComplete137Witness RR1296D4B2ActualRawWitnessReadback RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiBasis RR1296D4B2ActualNuCenterTrace RR1296D4B2ActualIdealQuotient RR1296D4B2ActualFourPointRecovery RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualCenteredOrderMul AtlasD6OrderBridge AtlasD6PhysicalPairLaw AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasD6NuCombine AtlasRaw137 AtlasCofSpectral D6Tag1DnormActual GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness Module Matrix
open scoped NumberField
variable {F O:Type*}[Field F][CharZero F][NumberField F][CommRing O]
variable (q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=𝓞 F) q)]
noncomputable local instance : Algebra (ZMod q) (qRing (O:=𝓞 F) q) := qRingAlgebra q
lemma actual_137_numberfield_start (r:ℕ)[Fact r.Prime](hr4:IsCoprime 4 (r:ℤ))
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
 (hkerq:∀x:𝓞 F,x∈Q↔evq (Ideal.Quotient.mk (qIdeal q) x)=0)
 (u0 i0:ℤ)(hu0:(u0:ZMod q)=evq (Ideal.Quotient.mk (qIdeal q) (-P^2-P^5)))
 (hi0:(i0:ZMod q)=evq (Ideal.Quotient.mk (qIdeal q) (1+P^3)))
 (x4 y4:Fin 4→ℤ)
 (hz4:∀j,((band j:ℤ):ZMod q)*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1)))≠0)
 (hX4:∀j,(x4 j:ZMod q)*(((band j:ℤ):ZMod q)*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1))))=(A j:ZMod q)*(b j:ZMod q)*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1)))
 (hY4:∀j,(y4 j:ZMod q)*(((band j:ℤ):ZMod q)*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1))))=(C j:ZMod q)):
 ∃v:Fin 137→ℤ,∃s:Start ℤ,s.raw=pad137 v ∧ mapStart (Int.castRingHom ℚ) s=Qstart s.raw ∧ s.q=(q:ℤ) ∧ rInt v=(r:ℤ)∧
 (s.b:ZMod q)≠0 ∧ (u0:ZMod q)*(s.b:ZMod q)=(s.bU:ZMod q) ∧ (i0:ZMod q)*(s.b:ZMod q)=(s.bI:ZMod q)∧
 (∀j,(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod q)≠0) ∧
 (∀j,(x4 j:ZMod q)*(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod q)=((s.pts.x j).num:ZMod q))∧
 (∀j,(y4 j:ZMod q)*(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod q)=((s.pts.y j).num:ZMod q)):=by
 obtain ⟨v,hqv,hrv,lam,n,nu,ni,mout,Hlam,Hb,Hbu,Hbi,Hn,Hnu,Hni,HP⟩:=actual_137_base_four_completion q r hr4 B0 p0 hB0 hp0 x hx ev hker B1 P z hB1 u i hu hi hpU d t0 m A B b C hterm hzU evU hpEq hzEq β hβr hβ hB hcurve hcop h6B hd8 hrt hrb Q R hq hrm hcr hQ hR hprincipal h6 evq E hE heig hkerq
 obtain ⟨s,Hstart,Hraw,Hq,Hb0,Hbu0,Hbi0,Hpts⟩:=actual_137_start_residues q v hqv n nu ni Hb Hbu Hbi mout (fun j=>(HP j).1)
 have H0:mapStart (Int.castRingHom ℚ) s=Qstart s.raw:=by rw [Hraw];exact Hstart
 have Hbq:(s.b:ZMod q)=lam:=by rw [Hb0,Hn]
 have Hbuq:(s.bU:ZMod q)=lam*evq (Ideal.Quotient.mk (qIdeal q) (-P^2-P^5)):=by rw [Hbu0,Hnu]
 have Hbiq:(s.bI:ZMod q)=lam*evq (Ideal.Quotient.mk (qIdeal q) (1+P^3)):=by rw [Hbi0,Hni]
 have HC(j:Fin 4):((s.pts.x j).num:ZMod q)=lam*((A j:ZMod q)*(b j:ZMod q)*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1))) ∧
  ((s.pts.y j).num:ZMod q)=lam*(C j:ZMod q) ∧ ((s.pts.z j).num:ZMod q)=lam*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1))):=by
  obtain ⟨HX,HY,HZ⟩:=Hpts j
  have HH:castPoint (K:=ZMod q) (integerPoint v j (mout j) n)=_ :=(HP j).2
  have H1:=congrArg Prod.fst HH
  have H2:=congrArg (fun t:ZMod q×ZMod q×ZMod q=>t.2.1) HH
  have H3:=congrArg (fun t:ZMod q×ZMod q×ZMod q=>t.2.2) HH
  rw [HX,HY,HZ]
  exact ⟨H1,H2,H3⟩
 refine ⟨v,s,Hraw,H0,Hq,hrv,?_⟩
 exact actual_start_geometry_input q s lam Hlam _ _ _ _ _ Hbq Hbuq Hbiq HC u0 i0 hu0 hi0 x4 y4 hz4 hX4 hY4
#print axioms actual_137_numberfield_start
end RR1296D4B2Actual137NumberFieldStart

