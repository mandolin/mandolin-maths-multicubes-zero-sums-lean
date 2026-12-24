import RR1296D4B2ActualRawWitnessCompleteStart
import RR1296D4B2ActualCenteredProduct
import D6CleanActualSixNu
namespace RR1296D4B2ActualSpecialWRootTape
open RR1296D4B2ActualRawWitnessCompleteStart RR1296D4B2ActualCenteredProduct AtlasD6ActualIntegerSpectral AtlasD6ActualSpectrumPair AtlasD6ActualSixNu AtlasD6PhysicalTau AtlasSixBridge AtlasMaskTensor AtlasEmbed AtlasRaw137 D6Tag1DnormActual AtlasIntegralBasis AtlasD6NeutralNorm AtlasCofSpectral RR1296D4B2ActualSpectralWitness GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
lemma actual_w0_centered (v:Fin 137→ℤ)(hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs):
 w0 v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc ((-newA v) j)) := by
  have H:=(actual_U_W_witness v hg hl hf).2.2 0
  have E:embInt (-newA v)=-readA (embed v) := by
    rw [←neg_one_smul ℤ (newA v),embInt_scale,embed_A,←emb_A_int]
    simp
  funext m
  unfold w0 T
  rw [congrFun H m,←congrFun E m,embed_enc]
lemma actual_w1_centered (v:Fin 137→ℤ)(j:Fin 4)(hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs):
 w1 v j=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc ((-newA v) j)) := by
  have H:=(actual_U_W_witness v hg hl hf).2.2 j.succ
  have E:embInt (-newA v)=-readA (embed v) := by
    rw [←neg_one_smul ℤ (newA v),embInt_scale,embed_A,←emb_A_int]
    simp
  funext m
  unfold w1 T
  rw [congrFun H m,←congrFun E m,embed_enc]
def rootWeight (j:Fin 4)(k:Fin 16):ℤ:=if k=D6ActualJbase.mark j then 2 else if k=0 then -1 else 0
def rootInt (j:Fin 4):TapeInt := fun k=>rootWeight j k • AtlasSix.one6
lemma rootWeight_coeff (j:Fin 4)(m:Fin 16): (∑ k:Fin 16,BN k m*(rootWeight j k:ℚ))=if m=D6ActualJbase.mark j then 1 else 0 := by revert j m;decide +kernel
lemma actual_rootTape_centered (j:Fin 4): (rootTape j:Fin 16→W)=centerEmbed (scalar (1/2:ℚ)) 4 (fun k=>intEnc (rootInt j k)) := by
  funext m
  change rootTape j m=centerEmbed (scalarHom (1/2:ℚ)) 4 (fun k=>intEnc (rootInt j k)) m
  rw [center_array16 scalarHom]
  unfold rootInt
  simp_rw [intEnc_scalar]
  change _=∑ k:Fin 16,scalarHom (BN k m)*scalarHom (rootWeight j k:ℚ)
  simp_rw [←map_mul,←map_sum]
  rw [rootWeight_coeff]
  unfold rootTape
  split_ifs <;> simp
lemma actual_tt_centered (v:Fin 137→ℤ)(j:Fin 4)(A:TapeInt):
 tt v j (centerEmbed (scalar (1/2:ℚ)) 4 (fun k=>intEnc (A k)))=centerEmbed (scalar (1/2:ℚ)) 4 (fun k=>intEnc (centerConvInt (sigmaInt v) (rootInt j) A k)) := by
 unfold tt tauTape
 rw [actual_rootTape_centered,actual_centered_product]
#print axioms actual_w0_centered
#print axioms actual_w1_centered
#print axioms actual_rootTape_centered
#print axioms actual_tt_centered
end RR1296D4B2ActualSpecialWRootTape


