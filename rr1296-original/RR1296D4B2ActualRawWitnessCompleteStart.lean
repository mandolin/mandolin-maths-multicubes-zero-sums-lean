import RR1296D4B2ActualRawWitnessStart
import RR1296D4B2ActualRaw137FourBlocks
namespace RR1296D4B2ActualRawWitnessCompleteStart
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
open RR1296D4B2ActualRawWitnessStart RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualSpectralWitness RR1296D4B2ActualSourceWeights
open AtlasRaw137 AtlasCofSpectral AtlasD6PhysicalRead AtlasD6PhysicalProduction AtlasEmbed
open scoped BigOperators
lemma rawBlock_read (v:Fin 137→ℤ) (j:Fin 4) (i:Fin 7) : v (blockIdx j i)=rawBlock v j i := rfl
lemma actual_source_raw_delta (v:Fin 137→ℤ) (r:ℤ) (j:Fin 4) : rawDelta (embed v) (r:ℚ) j=(actualRawDelta r v j:ℚ) := by
  unfold rawDelta actualRawDelta
  rw [embed_block,embed_block]
  simp [blockInt,rawBlock_read,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow] <;> ring
lemma actual_raw_c_int (v:Fin 137→ℤ) (j:Fin 4) : cFactorInt v j=actualRawC (rInt v) v j := by
  unfold cFactorInt actualRawC actualRawDelta blockInt blockKappa
  simp [rawBlock_read] <;> ring <;> simp
lemma actual_raw_d_int (v:Fin 137→ℤ) (j:Fin 4) :
    (rawF (embed v) (rInt v:ℚ) j).d=(rInt v*actualRawD1 (rInt v) v j:ℤ) := by
  change (rInt v:ℚ)*((rInt v:ℚ)^2*(AtlasRaw137.readBlock (embed v) j 0^2+(rInt v:ℚ)*AtlasRaw137.readBlock (embed v) j 1)*(AtlasRaw137.readBlock (embed v) j 2^3+(factorK j:ℚ)*AtlasRaw137.readBlock (embed v) j 4^3)-AtlasRaw137.readBlock (embed v) j 3^2*AtlasRaw137.readBlock (embed v) j 4)=_
  simp_rw [embed_block]
  unfold actualRawD1 actualRawDelta blockKappa factorK
  fin_cases j <;> simp [blockInt,rawBlock_read,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_add] <;> ring <;> simp
lemma actual_source_factors (v:Fin 137→ℤ) (hr:rInt v≠0)
    (hc:∀j,actualRawC (rInt v) v j=1) (hd:∀j,actualRawD1 (rInt v) v j=0) :
    rawF (embed v) (exactStart (embed v)).r=fs := by
  rw [r_exact]
  apply rawF_is_fs _ _ (by exact_mod_cast hr)
  intro j
  constructor
  · rw [show (rawF (embed v) (rInt v:ℚ) j).c=(actualFact (embed v) (rInt v:ℚ) j).1 from congrArg Prod.fst (fact_cast_exact _ _ _),cFactor_exact,actual_raw_c_int,hc];norm_num
  · rw [actual_raw_d_int,hd,mul_zero];norm_num
lemma actual_raw_gamma_center (v:Fin 137→ℤ) (hg:gammaInt v=1) (hl:rhoInt v=rInt v*v 136) :
    (exactStart (embed v)).gamma=1 ∧ (exactStart (embed v)).c=1 := by
  rw [gamma_exact,c_exact,hg,cInt,hg,hl]
  simp
lemma source_ds0_one (raw:Fin 137→ℤ) (r:ℚ) : srcDs raw r 0=1 := by
  rfl
lemma actual_U_W_witness (v:Fin 137→ℤ) (hg:gammaInt v=1) (hl:rhoInt v=rInt v*v 136)
    (hf:rawF (embed v) (exactStart (embed v)).r=fs) :
    (exactStart (embed v)).U = AtlasXorPower.unitTape+readA (embed v) ∧
    (exactStart (embed v)).Ut=0 ∧
    ∀ j:Fin 5, (fun m=>weightedTape (srcDs (embed v) (exactStart (embed v)).r) (rawK v) (exactStart (embed v)).c 80 (srcW (embed v) (exactStart (embed v)).r j) m)= -readA (embed v) := by
  obtain ⟨Hγ,HC⟩:=actual_raw_gamma_center v hg hl
  have HK:rawK v=readA (embed v) := by simp [rawK,Hγ]
  let r:=(exactStart (embed v)).r
  let p:=AtlasXorPower.powerTape AtlasSix.mul (srcDs (embed v) r) (readA (embed v))
  have p0:p 0=AtlasXorPower.unitTape:=rfl
  have p1:p 1=readA (embed v):=actual_source_powers _ (source_ds0_one _ _)
  constructor
  · funext m
    rw [rawU_exact,HK,HC]
    unfold weightedTape
    change (∑ i : Fin 82,(srcE (embed v) r i * 1^(81-i.val)) • p i.val m)=_
    have hE (i:Fin 82):srcE (embed v) r i=en r i.val := by rw [srcE_special _ _ hf,en_closed]
    simp_rw [hE]
    have h:=congrFun (actual_U_weighted r p) m
    simpa [p0,p1,Finset.sum_apply,Pi.smul_apply] using h
  constructor
  · funext m k
    change (∑ i:Fin 82,srcEp (embed v) r i*(exactStart (embed v)).c^(81-i.val)*AtlasXorPower.powerTape AtlasSix.mul (srcDs (embed v) r) ((exactStart (embed v)).gamma • readA (embed v)) i.val m k)=0
    apply Finset.sum_eq_zero
    intro i _
    rw [srcEp_special _ r hf i,zero_mul,zero_mul]
  · intro j
    funext m
    rw [HK,HC]
    unfold weightedTape
    have hW (i:Fin 81):srcW (embed v) r j i=physicalW r fs j i := by change physicalW r (rawF (embed v) r) j i=_;rw [hf]
    change (∑ i:Fin 81,(srcW (embed v) r j i*1^(80-i.val)) • p i.val m)=_
    simp_rw [hW]
    change (∑ i:Fin 81,(physicalW r fs j i*1^(80-i.val)) • p i.val m)=_
    have h:=congrFun (actual_W_weighted r j p) m
    simpa [p1,Finset.sum_apply,Pi.smul_apply] using h
#print axioms actual_source_factors
#print axioms actual_raw_gamma_center
#print axioms actual_U_W_witness
end RR1296D4B2ActualRawWitnessCompleteStart


