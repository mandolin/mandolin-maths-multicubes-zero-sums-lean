import RR1296D4B2Actual137NumberFieldStart
import RR1296D4B2ActualNumberFieldBaseAndFour
namespace RR1296D4B2ActualNumberFieldGammaFull
open RR1296D4B2Actual137NumberFieldStart RR1296D4B2ActualStartGeometryPre137 RR1296D4B2ActualGeometryPhysicalMatrix RR1296D4B2ActualGeometrySupportH RR1296D4B2ActualEarlyGeometryDZ D6ActualProjectedTagOne D6Tag1ActualBasis GammaActualFixedBasis D6LiteralTapes Polynomial AtlasD6ActualFinalPoly RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT RR1296D4B2Actual137BaseFourCompletion RR1296D4B2Actual137StartResidues RR1296D4B2Actual137GeometryInput D6FormalActualPorts D6Tag1ActualProjective AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs RR1296D4B2ActualNumberFieldBaseAndFour AtlasD6ActualStartupValues NumberField RR1296D4B2ActualNumberFieldFourPoint RR1296D4B2ActualNumberFieldRoots RR1296D4B2ActualSelectedFieldRoots RR1296D4B2ActualComplete137Witness RR1296D4B2ActualRawWitnessReadback RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiBasis RR1296D4B2ActualNuCenterTrace RR1296D4B2ActualIdealQuotient RR1296D4B2ActualFourPointRecovery RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualCenteredOrderMul AtlasD6OrderBridge AtlasD6PhysicalPairLaw AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasD6NuCombine AtlasRaw137 AtlasCofSpectral D6Tag1DnormActual GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness Module Matrix
open scoped NumberField
variable {F O:Type*}[Field F][CharZero F][NumberField F][CommRing O]
variable (q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=𝓞 F) q)]
noncomputable local instance : Algebra (ZMod q) (qRing (O:=𝓞 F) q) := qRingAlgebra q
lemma actual_numberfield_gamma_full (r:ℕ)[Fact r.Prime](hr4:IsCoprime 4 (r:ℤ))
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
 (hY4:∀j,(y4 j:ZMod q)*(((band j:ℤ):ZMod q)*((d j:ZMod q)*(b j:ZMod q)^3*evq (Ideal.Quotient.mk (qIdeal q) (2*z j-1))))=(C j:ZMod q))
 (hy1:(y4 1:ZMod q)≠0)(hx2:(x4 2:ZMod q)≠0)(hy3p:((y4 3+2:ℤ):ZMod q)≠0)(hy3m:((y4 3-2:ℤ):ZMod q)≠0)
 (cL:Fin 18→ℤ)(cR:Fin 6→ℤ)
 (hdet:(left18 (geometryV (u0:ZMod q) (i0:ZMod q) (fun j=>(x4 j:ZMod q)) (fun j=>(y4 j:ZMod q)))).det≠0)
 (hkerGeom:let M:=geometryV (u0:ZMod q) (i0:ZMod q) (fun j=>(x4 j:ZMod q)) (fun j=>(y4 j:ZMod q))
 left18 M*ᵥ(fun j=>(cL j:ZMod q))+right6 M*ᵥ(fun j=>(cR j:ZMod q))=0)
 (h0c:∀j,IsCoprime (geometryH0 (u0:ZMod q)) (geometryD (fun j=>(y4 j:ZMod q)) j))
 (hpair:∀i j:Fin 4,i<j→IsCoprime (geometryD (fun j=>(y4 j:ZMod q)) i) (geometryD (fun j=>(y4 j:ZMod q)) j))
 (Asec Bsec C0:(ZMod q)[X])
 (hABC:let c:=fixedStart (u0:ZMod q) (i0:ZMod q) sourceBasis (fun j=>((Sum.elim cL cR (col.symm j):ℤ):ZMod q))
 Asec=polyOf (fun j:Fin 12=>c ⟨j.val,by omega⟩) ∧ Bsec=polyOf (fun j:Fin 10=>c ⟨12+j.val,by omega⟩) ∧ C0=polyOf (fun j:Fin 8=>c ⟨22+j.val,by omega⟩))
 (h33:(GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P Asec Bsec C0).coeff 33≠0)
 (x9 z9 t9:Fin 9→ZMod q)(hx9:Function.Injective x9)(ht9:Function.Injective t9)(hxt:∀j,x9 j=2+36*t9 j)
 (hP:∀j,(z9 j)^3=GammaActualLowerTerminal.P.eval (x9 j))
 (hSec:∀j,Asec.eval (x9 j)+Bsec.eval (x9 j)*z9 j+C0.eval (x9 j)*(z9 j)^2=0)
  (hH:let Y:=fun j=>(y4 j:ZMod q);∀j,(geometryH0 (u0:ZMod q)*geometryD Y 0*geometryD Y 1*geometryD Y 2*geometryD Y 3).eval (x9 j)≠0)
 (hRgeom:∀j,(Bsec^2-Asec*C0).eval (x9 j)≠0)
 (D Y g a:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)(hY:Y.natDegree<9)(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)
 (hDt:∀j,(D.map (Int.castRingHom (ZMod q))).eval (t9 j)=0)
 (hYt:∀j,(Y.map (Int.castRingHom (ZMod q))).eval (t9 j)=81*((6:ZMod q)⁻¹)^5*z9 j)
 (hYg:∀j,(Y.map (Int.castRingHom (ZMod q))).eval (t9 j)=(g.map (Int.castRingHom (ZMod q))).eval (t9 j))
 (ha0:∀j,(a.map (Int.castRingHom (ZMod q))).eval (t9 j)=0)
 (f:ℤ[X])(hf:f.Monic)(hf33:f.natDegree=33)(hfEq:f=g^3-targetP)
 (n:ℕ)(hn:0<n)(t y H S Z Eout:ℤ)(hroot:(n:ℤ)∣f.eval t)(hgy:((g.eval t:ℤ):ZMod n)=(y:ZMod n))
 (hNorm:Algebra.norm ℤ (AdjoinRoot.mk f a)=(n:ℤ)*(q:ℤ)^9)
 (hsum:Ideal.span ({AdjoinRoot.mk f a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t)
 (hS:(S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))(hZ:(Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n))
 (hEout:4*Z^3-S^6+H^6=(n:ℤ)*Eout):
 ∃v:Fin 364→ℤ,(outQ v).1=(n:ℚ)∧(outQ v).2.1=(H:ℚ)∧(outQ v).2.2.1=(S:ℚ)∧(outQ v).2.2.2.1=(Z:ℚ)∧(outQ v).2.2.2.2=(Eout:ℚ):=by
 obtain ⟨v,s,Hraw,Hstart,Hq,Hr,Hb0,Hu0,Hi0,Hz,HX,HY⟩:=actual_137_numberfield_start q r hr4 B0 p0 hB0 hp0 x hx ev hker B1 P z hB1 u i hu hi hpU d t0 m A B b C hterm hzU evU hpEq hzEq β hβr hβ hB hcurve hcop h6B hd8 hrt hrb Q R hq hrm hcr hQ hR hprincipal h6 evq E hE heig hkerq u0 i0 hu0 hi0 x4 y4 hz4 hX4 hY4
 have Hnorm:(Algebra.norm ℤ (AdjoinRoot.mk f a))=(n:ℤ)*s.q^9:=by rw [Hq];exact hNorm
 obtain ⟨w,_,H1,H2,H3,H4,H5⟩:=actual_start_geometry_pre137 q h6 s Hq Hstart u0 i0 Hb0 Hu0 Hi0 x4 y4 Hz HX HY hy1 hx2 hy3p hy3m cL cR hdet hkerGeom h0c hpair Asec Bsec C0 hABC h33 x9 z9 t9 hx9 ht9 hxt hP hSec hH hRgeom D Y g a hD hD9 hY hg hg11 ha hDt hYt hYg ha0 f hf hf33 hfEq n hn t y H S Z Eout hroot hgy Hnorm hsum hS hZ hEout
 exact ⟨w,H1,H2,H3,H4,H5⟩
#print axioms actual_numberfield_gamma_full
end RR1296D4B2ActualNumberFieldGammaFull
