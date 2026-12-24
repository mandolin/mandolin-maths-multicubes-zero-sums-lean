import D6SourceCoefficientPointXYZ
import D6SourceCoefficientActual5Scalars
set_option linter.all false
namespace AtlasD6CoefficientActual
open AtlasD6UniversalStart AtlasD6SourceLabel MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyJ AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap D6ActualJbase AtlasD6RelativeMap AtlasD6PolyCof AtlasD6PolyTape AtlasD6ActualStartupUnit D6Tag1ActualUpperPorts D6Tag1CofactorPoint D6FormalActualPorts
open GammaActualRawAST.Cof137
noncomputable section
theorem cofP_Q_coeff (j:Fin 4)(i:Fin 6):hasIntegralCoeffs (256*cofP.Q j i):=by
 have w0:=coeff_W0_center
 have w1:=coeff_W1_center j
 have t0:=coeff_tt j _ w0
 have t1:=coeff_tt j _ w1
 fin_cases i
 · have h:=coeff_scaledQval _ _ _ _ _ t1 t1 w1 (coeff_ss j _ w1) coeff_liftZero
   rw [map_mul,map_ofNat] at h
   exact h
 · have h:=coeff_scaledQval _ _ _ _ _ t1 t0 w1 (coeff_ss j _ w0) coeff_liftZero
   rw [map_mul,map_ofNat] at h
   exact h
 · have h:=coeff_scaledQval _ _ _ _ _ t0 t0 w0 (coeff_ss j _ w0) coeff_liftZero
   rw [map_mul,map_ofNat] at h
   exact h
 · have h:=coeff_scaledQval _ _ _ _ _ w1 t1 w0 (coeff_tt j _ (coeff_W2_center j)) (coeff_tt j _ (coeff_S1_center j))
   rw [map_mul,map_ofNat] at h
   exact h
 · have h:=coeff_scaledQval _ _ _ _ _ w1 (coeff_tt j _ (coeff_W2_center j)) w0 (coeff_tt j _ (coeff_W3_center j)) (coeff_tt j _ (coeff_S2_center j))
   rw [map_mul,map_ofNat] at h
   exact h
 · have h:=coeff_scaledQval _ _ _ _ _ w1 t0 w0 t1 coeff_liftZero
   rw [map_mul,map_ofNat] at h
   exact h
theorem hasIntegral_neg {x:PP}(h:hasIntegralCoeffs x):hasIntegralCoeffs (-x):=by
 obtain ⟨a,rfl⟩:=h
 exact ⟨-a,map_neg _ _⟩
def WrapP (aa ab ac ad d cj r Bj mu s lm b q1 q2 q3 q4 q5 q6:PP):PP:=
 (aa*mu+ab*s)*q1+ac*s*q2+ad*s*q3+d*((lm-cj*b)*q4+b*q5+(r*Bj*b-cj*lm)*q6)
theorem wrapP_coeff (aa ab ac ad d cj r Bj mu s lm b q1 q2 q3 q4 q5 q6:PP)
 (ha:hasIntegralCoeffs aa)(hab:hasIntegralCoeffs ab)(hac:hasIntegralCoeffs ac)(had:hasIntegralCoeffs ad)(hd:hasIntegralCoeffs d)(hcj:hasIntegralCoeffs cj)(hr:hasIntegralCoeffs r)(hBj:hasIntegralCoeffs Bj)
 (hm:hasIntegralCoeffs (16*mu))(hs:hasIntegralCoeffs (16*s))(hl:hasIntegralCoeffs (16*lm))(hb:hasIntegralCoeffs (16*b))
 (h1:hasIntegralCoeffs (256*q1))(h2:hasIntegralCoeffs (256*q2))(h3:hasIntegralCoeffs (256*q3))(h4:hasIntegralCoeffs (256*q4))(h5:hasIntegralCoeffs (256*q5))(h6:hasIntegralCoeffs (256*q6)):
 hasIntegralCoeffs (4096*WrapP aa ab ac ad d cj r Bj mu s lm b q1 q2 q3 q4 q5 q6):=by
 have H:=hasIntegral_add (hasIntegral_add (hasIntegral_mul (hasIntegral_add (hasIntegral_mul ha hm) (hasIntegral_mul hab hs)) h1) (hasIntegral_mul (hasIntegral_mul hac hs) h2)) (hasIntegral_mul (hasIntegral_mul had hs) h3)
 have H2:=hasIntegral_mul hd (hasIntegral_add (hasIntegral_add (hasIntegral_mul (hasIntegral_sub hl (hasIntegral_mul hcj hb)) h4) (hasIntegral_mul hb h5)) (hasIntegral_mul (hasIntegral_sub (hasIntegral_mul (hasIntegral_mul hr hBj) hb) (hasIntegral_mul hcj hl)) h6))
 have HH:=hasIntegral_add H H2
 convert HH using 1 <;> unfold WrapP <;> ring
theorem point_E_coeff (j:Fin 4):hasIntegralCoeffs (pointsP.E j).num:=by
 let B:=pBlk j
 let R:=cofP.R
 let F:=pFac j
 obtain ⟨ht,hn,hP,hY,hZ,hL,hN⟩:=pBlk_coeff j
 obtain ⟨hc,hBj,ha,hd⟩:=pFac_coeff j
 have hr:=cofP_R_coeff
 have hm:=cofP_mu_coeff j
 have hs:=cofP_sig_coeff j
 have hl:=cofP_lam_coeff j
 have hb:=cofP_b_coeff j
 have hk:hasIntegralCoeffs (factorK j:PP):=⟨(factorK j:LocalPI),by simp⟩
 have h3:hasIntegralCoeffs (3:PP):=hasIntegral_nat 3
 let aa:PP:=(R*B.P)^3+(factorK j:PP)*(R*B.Z)^3
 let ab:PP:= -3*F.d*R*R*(B.P*B.P*B.L+(factorK j:PP)*B.Z*B.Z*B.N)
 let ac:PP:=3*F.d*F.d*R*(B.P*B.L*B.L+(factorK j:PP)*B.Z*B.N*B.N)
 let ad:PP:= -F.d^3*(B.L^3+(factorK j:PP)*B.N^3)
 have haa:hasIntegralCoeffs aa:=hasIntegral_add (hasIntegral_pow (hasIntegral_mul hr hP) 3) (hasIntegral_mul hk (hasIntegral_pow (hasIntegral_mul hr hZ) 3))
 have hab:hasIntegralCoeffs ab:=hasIntegral_mul (hasIntegral_mul (hasIntegral_mul (hasIntegral_mul (hasIntegral_neg h3) hd) hr) hr) (hasIntegral_add (hasIntegral_mul (hasIntegral_mul hP hP) hL) (hasIntegral_mul (hasIntegral_mul (hasIntegral_mul hk hZ) hZ) hN))
 have hac:hasIntegralCoeffs ac:=hasIntegral_mul (hasIntegral_mul (hasIntegral_mul (hasIntegral_mul h3 hd) hd) hr) (hasIntegral_add (hasIntegral_mul (hasIntegral_mul hP hL) hL) (hasIntegral_mul (hasIntegral_mul (hasIntegral_mul hk hZ) hN) hN))
 have had:hasIntegralCoeffs ad:=hasIntegral_mul (hasIntegral_neg (hasIntegral_pow hd 3)) (hasIntegral_add (hasIntegral_pow hL 3) (hasIntegral_mul hk (hasIntegral_pow hN 3)))
 change hasIntegralCoeffs (4096*WrapP aa ab ac ad F.d F.c R F.B (cofP.mu j) (cofP.sig j) (cofP.lam j) (cofP.b j) (cofP.Q j 0) (cofP.Q j 1) (cofP.Q j 2) (cofP.Q j 3) (cofP.Q j 4) (cofP.Q j 5))
 exact wrapP_coeff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ haa hab hac had hd hc hr hBj hm hs hl hb (cofP_Q_coeff j 0) (cofP_Q_coeff j 1) (cofP_Q_coeff j 2) (cofP_Q_coeff j 3) (cofP_Q_coeff j 4) (cofP_Q_coeff j 5)
theorem actualStartup_all22:
 ∃s:AtlasD6UniversalStart.Start LocalPI,mapStart localCoeffCast s=labelStartP:=
 singleStartup_from_22_coeffs coeff_pQ364 coeff_pB364 coeff_pBU364 coeff_pBI364 coeff_peU364 coeff_peI364
 (fun j=>(point_xyz_coeff j).1) (fun j=>(point_xyz_coeff j).2.1) (fun j=>(point_xyz_coeff j).2.2) point_E_coeff
#print axioms cofP_Q_coeff
#print axioms point_E_coeff
#print axioms actualStartup_all22
end
end AtlasD6CoefficientActual

