import RR1296D4B2ActualNuRow
import D6CleanActualIntegerSpectral
namespace RR1296D4B2ActualCenteredProduct
open AtlasD6ActualIntegerSpectral AtlasD6NuRead AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasRaw137 AtlasIntegralBasis D6Tag1DnormActual D6ActualJbase
lemma actual_mulAt_dmul (v:Fin 137→ℤ)(A B:Tape)(m:Fin 16) :
 mulAt (normInputs (embed v)).2.1 4 (fun j=>enc (A j)) (fun j=>enc (B j)) m=enc (AtlasXorPower.dmul AtlasSix.mul (srcDs (embed v) (exactStart (embed v)).r) A B m) := by
  unfold mulAt
  have h : AtlasXorPower.dmul AtlasSix.mul (srcDs (embed v) (exactStart (embed v)).r) A B m=∑ i:Fin 16,∑ j:Fin 16,if i.val^^^j.val=m.val then srcDs (embed v) (exactStart (embed v)).r (i.val&&&j.val) • AtlasSix.mul (A i) (B j) else 0 := by
    funext k
    simp only [AtlasXorPower.dmul,Finset.sum_apply]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    split_ifs <;> simp [Pi.smul_apply,smul_eq_mul]
  rw [h,enc_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [enc_sum]
  apply Finset.sum_congr rfl;intro j _
  unfold mulK
  have he : xorMask 4 i j=m ↔ i.val^^^j.val=m.val := by constructor <;> intro h; exact congrArg Fin.val h; exact Fin.ext h
  by_cases h':i.val^^^j.val=m.val
  · simp only [he,h',if_true]
    rw [enc_smul,enc_mul]
    let a:Fin 16:=⟨i.val&&&j.val,Nat.and_lt_two_pow _ j.isLt⟩
    have H:=actualDs_prefix (embed v) a
    change srcDs (embed v) (exactStart (embed v)).r (i.val&&&j.val)=_ at H
    rw [H]
    change enc (A i)*enc (B j)*maskPrefix (fun k=>scalar ((rawT (embed v) k)^2+(exactStart (embed v)).r*rawN (embed v) k)) 4 (i.val&&&j.val)=_
    rw [scalar_mask]; ring
  · simp [he,h',enc_zero]
lemma actual_centered_product (v:Fin 137→ℤ)(A B:TapeInt) :
 mulAt (normInputs (embed v)).2.1 4 (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j))) (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (B j)))=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (centerConvInt (sigmaInt v) A B j)) := by
  funext m
  rw [←show (fun j=>enc (embInt A j))=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)) from funext (embed_enc A),
      ←show (fun j=>enc (embInt B j))=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (B j)) from funext (embed_enc B),←embed_enc]
  refine (actual_mulAt_dmul v (embInt A) (embInt B) m).trans ?_
  have H:=dmul_embInt (embed v) (rInt v:ℚ) (sigmaInt v) (sigma_exact v) A B
  rw [←r_exact v] at H
  rw [H]
#print axioms actual_mulAt_dmul
#print axioms actual_centered_product
end RR1296D4B2ActualCenteredProduct


