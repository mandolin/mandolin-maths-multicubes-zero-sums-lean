import RR1296D4B2ActualFRootFromTarget
import RR1296D4B2ActualNumberFieldBaseAndFour
namespace RR1296D4B2ActualNumberFieldGammaTarget
open RR1296D4B2ActualFRootFromTarget RR1296D4B2ActualTargetFMonic RR1296D4B2ActualNumberFieldGammaRoots RR1296D4B2ActualNinePointsFromG RR1296D4B2ActualNumberFieldGammaNine RR1296D4B2ActualNineIntegralInterpolation RR1296D4B2ActualNumberFieldGammaGeom RR1296D4B2ActualGeometryKernelLifts RR1296D4B2ActualNumberFieldGammaFull RR1296D4B2Actual137NumberFieldStart RR1296D4B2ActualStartGeometryPre137 RR1296D4B2ActualGeometryPhysicalMatrix RR1296D4B2ActualGeometrySupportH RR1296D4B2ActualEarlyGeometryDZ D6ActualProjectedTagOne D6Tag1ActualBasis GammaActualFixedBasis D6LiteralTapes Polynomial AtlasD6ActualFinalPoly RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT RR1296D4B2Actual137BaseFourCompletion RR1296D4B2Actual137StartResidues RR1296D4B2Actual137GeometryInput D6FormalActualPorts D6Tag1ActualProjective AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs RR1296D4B2ActualNumberFieldBaseAndFour AtlasD6ActualStartupValues NumberField RR1296D4B2ActualNumberFieldFourPoint RR1296D4B2ActualNumberFieldRoots RR1296D4B2ActualSelectedFieldRoots RR1296D4B2ActualComplete137Witness RR1296D4B2ActualRawWitnessReadback RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiBasis RR1296D4B2ActualNuCenterTrace RR1296D4B2ActualIdealQuotient RR1296D4B2ActualFourPointRecovery RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualCenteredOrderMul AtlasD6OrderBridge AtlasD6PhysicalPairLaw AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasD6NuCombine AtlasRaw137 AtlasCofSpectral D6Tag1DnormActual GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness Module Matrix
open scoped NumberField
variable {F O:Type*}[Field F][CharZero F][NumberField F][CommRing O]
variable (q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=𝓞 F) q)]
noncomputable local instance : Algebra (ZMod q) (qRing (O:=𝓞 F) q) := qRingAlgebra q
lemma actual_numberfield_gamma_target (r:ℕ)[Fact r.Prime](hr4:IsCoprime 4 (r:ℤ))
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
 (u0 i0:ZMod q)(hu0:u0=evq (Ideal.Quotient.mk (qIdeal q) (-P^2-P^5)))
 (hi0:i0=evq (Ideal.Quotient.mk (qIdeal q) (1+P^3)))
 (x4 y4:Fin 4→ZMod q)
 (hz4:∀j,((band j:ℤ):ZMod q)*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1)))≠0)
 (hX4:∀j,x4 j*(((band j:ℤ):ZMod q)*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1))))=(A j:ZMod q)*(b j:ZMod q)*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1)))
 (hY4:∀j,y4 j*(((band j:ℤ):ZMod q)*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1))))=(C j:ZMod q))
 (hy1:y4 1≠0)(hx2:x4 2≠0)(hy3p:y4 3+2≠0)(hy3m:y4 3-2≠0)
 (a24:Fin 24→ZMod q)
 (hdet:(left18 (geometryV u0 i0 x4 y4)).det≠0)
 (hkerGeom:geometryV u0 i0 x4 y4 *ᵥ a24=0)
 (h0c:∀j,IsCoprime (geometryH0 u0) (geometryD y4 j))
 (hpair:∀i j:Fin 4,i<j→IsCoprime (geometryD y4 i) (geometryD y4 j))
 (Asec Bsec C0:(ZMod q)[X])
 (hABC:let c:=fixedStart u0 i0 sourceBasis a24
 Asec=polyOf (fun j:Fin 12=>c ⟨j.val,by omega⟩) ∧ Bsec=polyOf (fun j:Fin 10=>c ⟨12+j.val,by omega⟩) ∧ C0=polyOf (fun j:Fin 8=>c ⟨22+j.val,by omega⟩))
 (h33:(GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P Asec Bsec C0).coeff 33≠0)
 (g a f:ℤ[X])(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)(hfEq:f=g^3-targetP)
 (t9:Fin 9→ZMod q)(ht9:Function.Injective t9)
 (hfroot:∀j,(f.map (Int.castRingHom (ZMod q))).eval (t9 j)=0)
 (hSec:let G:=g.map (Int.castRingHom (ZMod q));∀j,Asec.eval (rootX (t9 j))+Bsec.eval (rootX (t9 j))*rootZ G (t9 j)+C0.eval (rootX (t9 j))*(rootZ G (t9 j))^2=0)
 (hH:∀j,(geometryH0 u0*geometryD y4 0*geometryD y4 1*geometryD y4 2*geometryD y4 3).eval (rootX (t9 j))≠0)
 (hRgeom:∀j,(Bsec^2-Asec*C0).eval (rootX (t9 j))≠0)
 (ha0:∀j,(a.map (Int.castRingHom (ZMod q))).eval (t9 j)=0)
 (n:ℕ)(hn:0<n)(t y H S Z Eout:ℤ)(hcTarget:IsCoprime (n:ℤ) (6*H))(hgy:((g.eval t:ℤ):ZMod n)=(y:ZMod n))
 (hNorm:Algebra.norm ℤ (AdjoinRoot.mk f a)=(n:ℤ)*(q:ℤ)^9)
 (hsum:Ideal.span ({AdjoinRoot.mk f a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t)
 (hS:(S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))(hZ:(Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n))
 (hEout:4*Z^3-S^6+H^6=(n:ℤ)*Eout):
 ∃v:Fin 364→ℤ,(outQ v).1=(n:ℚ)∧(outQ v).2.1=(H:ℚ)∧(outQ v).2.2.1=(S:ℚ)∧(outQ v).2.2.2.1=(Z:ℚ)∧(outQ v).2.2.2.2=(Eout:ℚ):=by
 have HF:=actual_g_cube_f_monic_degree g hg hg11
 have Hf:f.Monic:=hfEq.symm ▸ HF.1
 have Hf33:f.natDegree=33:=hfEq.symm ▸ HF.2
 have hroot:=original_target_f_root n g f hfEq t y H S Z Eout hcTarget hgy hS hZ hEout
 exact actual_numberfield_gamma_roots q r hr4 B0 p0 hB0 hp0 x hx ev hker B1 P z hB1 u i hu hi hpU d t0 m A B b C hterm hzU evU hpEq hzEq β hβr hβ hB hcurve hcop h6B hd8 hrt hrb Q R hq hrm hcr hQ hR hprincipal h6 evq E hE heig hkerq u0 i0 hu0 hi0 x4 y4 hz4 hX4 hY4 hy1 hx2 hy3p hy3m a24 hdet hkerGeom h0c hpair Asec Bsec C0 hABC h33 g a f hg hg11 ha Hf Hf33 hfEq t9 ht9 hfroot hSec hH hRgeom ha0 n hn t y H S Z Eout hroot hgy hNorm hsum hS hZ hEout
#print axioms actual_numberfield_gamma_target
end RR1296D4B2ActualNumberFieldGammaTarget
