import RR1296D4B2ActualSourceWeights
import D6CleanProductionSpectrum
namespace RR1296D4B2ActualRawWitnessStart
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
open RR1296D4B2ActualSpectralWitness RR1296D4B2ActualSpectralHi RR1296D4B2ActualSourceWeights
open AtlasRaw137 AtlasCofSpectral AtlasD6PhysicalRead AtlasD6PhysicalProduction AtlasEmbed
open scoped BigOperators
lemma fact_of_cd (r:ℚ) (k:ℤ) (v:Block ℚ) (hr:r≠0) (hc:(valFactor r k v).c=1) (hd:(valFactor r k v).d=0) :
    valFactor r k v=RR1296D4B2ActualSpectralWitness.fact := by
  have h1 : r^2*(v.t^2+r*v.n)*(v.P^3+(k:ℚ)*v.Z^3)-v.Y^2*v.Z=0 := by
    apply (mul_eq_zero.mp hd).resolve_left hr
  unfold valFactor RR1296D4B2ActualSpectralWitness.fact
  change _ at hc
  simp only [valFactor] at hc
  simp [hc,h1]
lemma rawF_is_fs (raw:Fin 137→ℤ) (r:ℚ) (hr:r≠0) (h:∀j,(rawF raw r j).c=1 ∧ (rawF raw r j).d=0) : rawF raw r=fs := by
  funext j
  exact fact_of_cd r _ _ hr (h j).1 (h j).2
lemma srcE_special (raw:Fin 137→ℤ) (r:ℚ) (hf:rawF raw r=fs) (j:Fin 82) : srcE raw r j=if j.val≤1 then 1 else 0 := by
  rw [srcE_old_exact,hf]
  exact en_closed r _
lemma srcEp_old_exact (raw:Fin 137→ℤ) (r:ℚ) (n:Fin 82):
    srcEp raw r n=(newtonReg r (trace4 r (rawF raw r)) n.val).hi := by
  have H:=congrArg Prod.snd (pair_newton r (trace4 r (rawF raw r)) n.val)
  have Htr: pair∘trace4 r (rawF raw r)=AtlasSpectral.tr4 r (fun j=>(rawF raw r j).c) (fun j=>(rawF raw r j).B) (fun j=>(rawF raw r j).a) := by
    funext i; exact pair_trace4 r (rawF raw r) i
  rw [Htr] at H
  unfold srcEp AtlasSpectral.actualEp
  have hc (j:Fin 4): (rawF raw r j).c=(actualFact raw r j).1:=congrArg Prod.fst (fact_cast_exact raw r j)
  have hb (j:Fin 4): (rawF raw r j).B=(actualFact raw r j).2.1:=congrArg (fun x=>x.2.1) (fact_cast_exact raw r j)
  have ha (j:Fin 4): (rawF raw r j).a=(actualFact raw r j).2.2:=congrArg (fun x=>x.2.2) (fact_cast_exact raw r j)
  simp_rw [←hc,←hb,←ha]
  exact H.symm
lemma srcEp_special (raw:Fin 137→ℤ) (r:ℚ) (hf:rawF raw r=fs) (j:Fin 82) : srcEp raw r j=0 := by rw [srcEp_old_exact,hf,actual_e_hi_zero]
lemma srcW_special (raw:Fin 137→ℤ) (r:ℚ) (hf:rawF raw r=fs) (i:Fin 5) (j:Fin 81) : srcW raw r i j=if j.val=1 then -1 else 0 := by
  unfold srcW
  change physicalW r (rawF raw r) i j=_
  rw [hf,actual_W_closed]
lemma actual_gamma_one (v:Fin 137→ℤ) (h:AtlasSix.gammaOf (readX (embed v)) (readPhi (embed v))=1) : (exactStart (embed v)).gamma=1 := h
lemma actual_z_witness (raw:Fin 137→ℤ) (hf:rawF raw (exactStart raw).r=fs) :
    (exactStart raw).z=AtlasSix.one6+AtlasSix.dev (readA raw) (rawTau raw) := by
  change AtlasSix.mkZ (readA raw) (rawTau raw) (srcE raw (exactStart raw).r 1)=_
  rw [srcE_special _ _ hf]
  simp [AtlasSix.mkZ]
lemma actual_center_one (raw:Fin 137→ℤ) (hg:(exactStart raw).gamma=1)
    (hEll:AtlasSix.rhoOf (readX raw) (readPhi raw) (exactStart raw).z=(exactStart raw).r*readEll raw) :
    (exactStart raw).c=1 := by
  change (exactStart raw).gamma-AtlasSix.rhoOf (readX raw) (readPhi raw) (exactStart raw).z+(exactStart raw).r*readEll raw=1
  rw [hg,hEll];ring
lemma actual_source_powers (raw:Fin 137→ℤ) (hds:srcDs raw (exactStart raw).r 0=1) :
    AtlasXorPower.powerTape AtlasSix.mul (srcDs raw (exactStart raw).r) (readA raw) 1=readA raw := by
  apply AtlasXorPower.power1
  · intro z; funext i; fin_cases i <;> simp [AtlasSix.mul]
  · exact AtlasSix.mul_one_actual
  · exact hds
#print axioms rawF_is_fs
#print axioms srcEp_special
#print axioms actual_z_witness
#print axioms actual_center_one
#print axioms actual_source_powers
end RR1296D4B2ActualRawWitnessStart

