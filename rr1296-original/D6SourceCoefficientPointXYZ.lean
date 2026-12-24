import D6SourceCoefficientTau
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyJ AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap D6ActualJbase AtlasD6RelativeMap AtlasD6PolyCof AtlasD6PolyTape AtlasD6ActualStartupUnit D6Tag1ActualUpperPorts D6Tag1CofactorPoint D6FormalActualPorts
open GammaActualRawAST.Cof137
noncomputable section
def pBlk (j:Fin 4):Block PP:=readBlock (raw137Of364 rawP) j
def iBlk (j:Fin 4):Block LocalPI:=readBlock iVar j
theorem pBlk_exact (j:Fin 4):mapBlock localCoeffCast (iBlk j)=pBlk j:=by
 unfold iBlk pBlk
 rw [block_map]
 congr 1
 funext i
 simp [Function.comp_def,iVar,localCoeffCast,rawP,raw137Of364]
theorem pBlk_coeff (j:Fin 4):
 hasIntegralCoeffs (pBlk j).t ∧ hasIntegralCoeffs (pBlk j).n ∧
 hasIntegralCoeffs (pBlk j).P ∧ hasIntegralCoeffs (pBlk j).Y ∧ hasIntegralCoeffs (pBlk j).Z ∧
 hasIntegralCoeffs (pBlk j).L ∧ hasIntegralCoeffs (pBlk j).N:=by
 rw [←pBlk_exact]
 exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
def pFac (j:Fin 4):Fact PP:=valFactor cofP.R (factorK j) (pBlk j)
def iFac (j:Fin 4):Fact LocalPI:=valFactor iR (factorK j) (iBlk j)
theorem pFac_exact (j:Fin 4):mapFact localCoeffCast (iFac j)=pFac j:=by
 unfold iFac pFac
 rw [←pBlk_exact,show cofP.R=liftP pR from rfl]
 unfold mapFact valFactor mapBlock
 simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,map_intCast,coeff_pR_exact]
theorem pFac_coeff (j:Fin 4):
 hasIntegralCoeffs (pFac j).c ∧ hasIntegralCoeffs (pFac j).B ∧
 hasIntegralCoeffs (pFac j).a ∧ hasIntegralCoeffs (pFac j).d:=by
 rw [←pFac_exact]
 exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
theorem cofP_mu_coeff (j:Fin 4):hasIntegralCoeffs (16*cofP.mu j):=by
 have h:=coeff_scaledNu (ptt j (tapeW1 j)) (coeff_tt j _ (coeff_W1_center j))
 rw [map_mul,map_ofNat] at h
 exact h
theorem cofP_sig_coeff (j:Fin 4):hasIntegralCoeffs (16*cofP.sig j):=by
 have h:=coeff_scaledNu (ptt j tapeW0) (coeff_tt j _ coeff_W0_center)
 rw [map_mul,map_ofNat] at h
 exact h
theorem cofP_lam_coeff (j:Fin 4):hasIntegralCoeffs (16*cofP.lam j):=by
 have h:=coeff_scaledNu (tapeW1 j) (coeff_W1_center j)
 rw [map_mul,map_ofNat] at h
 exact h
theorem cofP_b_coeff (j:Fin 4):hasIntegralCoeffs (16*cofP.b j):=by
 have h:=coeff_scaledNu tapeW0 coeff_W0_center
 rw [map_mul,map_ofNat] at h
 exact h
theorem cofP_R_coeff:hasIntegralCoeffs cofP.R:=coeff_pR
theorem point_xyz_coeff (j:Fin 4):hasIntegralCoeffs (pointsP.x j).num ∧ hasIntegralCoeffs (pointsP.y j).num ∧ hasIntegralCoeffs (pointsP.z j).num:=by
 obtain ⟨ht,hn,hP,hY,hZ,hL,hN⟩:=pBlk_coeff j
 obtain ⟨hc,hB,ha,hd⟩:=pFac_coeff j
 have hR:=cofP_R_coeff
 have hm:=cofP_mu_coeff j
 have hs:=cofP_sig_coeff j
 have hl:=cofP_lam_coeff j
 refine ⟨?_,?_,?_⟩
 · change hasIntegralCoeffs (16*(cofP.R*(pBlk j).P*cofP.mu j-(pFac j).d*(pBlk j).L*cofP.sig j))
   have h:=hasIntegral_sub (hasIntegral_mul (hasIntegral_mul hR hP) hm) (hasIntegral_mul (hasIntegral_mul hd hL) hs)
   convert h using 1
   ring
 · change hasIntegralCoeffs (16*((pBlk j).Y*cofP.lam j))
   have h:=hasIntegral_mul hY hl
   convert h using 1
   ring
 · change hasIntegralCoeffs (16*(cofP.R*(pBlk j).Z*cofP.mu j-(pFac j).d*(pBlk j).N*cofP.sig j))
   have h:=hasIntegral_sub (hasIntegral_mul (hasIntegral_mul hR hZ) hm) (hasIntegral_mul (hasIntegral_mul hd hN) hs)
   convert h using 1
   ring
#print axioms pBlk_exact
#print axioms pFac_exact
#print axioms point_xyz_coeff
end
end AtlasD6CoefficientActual
