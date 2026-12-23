import D6CleanActualIntStart
namespace AtlasD6ActualIntegerSpectral
open AtlasD6ActualSpectrumPair AtlasD6PhysicalProduction AtlasD6PhysicalRead AtlasD6PhysicalAux AtlasSixBridge AtlasEmbed AtlasRaw137 AtlasMaskTensor D6Tag1DnormActual
def centeredWeight (v:Fin 137→ℤ)(n:Nat)(co:Fin (n+1)→ℤ):TapeInt :=
 ∑ j:Fin (n+1),(co j*cInt v^(n-j.val)) • powersInt (sigmaInt v) (gammaInt v • newA v) j.val
lemma cast_centeredWeight (v:Fin 137→ℤ)(n:Nat)(co:Fin (n+1)→ℤ):
 castTape (centeredWeight v n co)=∑ j:Fin (n+1),((co j:ℚ)*(cInt v:ℚ)^(n-j.val)) • castTape (powersInt (sigmaInt v) (gammaInt v • newA v) j.val):=by
 funext k i
 simp [castTape,centeredWeight,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_pow]
lemma weighted_int (v:Fin 137→ℤ)(n:Nat)(co:Fin (n+1)→ℤ)(m:Fin 16):
 weightedTape (srcDs (embed v) (exactStart (embed v)).r) (rawK v) (exactStart (embed v)).c n (fun j=>(co j:ℚ)) m=embInt (centeredWeight v n co) m := by
 unfold weightedTape rawK
 rw [gamma_exact,embed_A,←emb_A_int,←embInt_scale,c_exact,r_exact]
 simp_rw [power_emb (embed v) (rInt v:ℚ) (sigmaInt v) (sigma_exact v)]
 have h : embInt (centeredWeight v n co) =
   ∑ j:Fin (n+1),((co j:ℚ)*(cInt v:ℚ)^(n-j.val)) • embInt (powersInt (sigmaInt v) (gammaInt v • newA v) j.val) := by
   unfold embInt
   change embLM (castTape (centeredWeight v n co))=_
   rw [cast_centeredWeight,map_sum]
   simp only [map_smul]
   rfl
 rw [h]
 simp only [Finset.sum_apply,Pi.smul_apply]
lemma embed_enc (a:TapeInt)(i:Fin 16):
 enc (embInt a i)=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j)) i:=by
 change enc (embInt a i)=centerEmbed (scalarHom (1/2:ℚ)) 4 (fun j=>intEnc (a j)) i
 rw [center_array16 scalarHom]
 unfold embInt emb
 rw [enc_sum]
 simp only [enc_smul]
 rfl
theorem T_int (v:Fin 137→ℤ)(n:Nat)(co:Fin (n+1)→ℚ)(h:∀j,∃ z:ℤ,(z:ℚ)=co j):
 ∃ a:TapeInt,T v n co=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j)):=by
 choose z hz using h
 have hco:co=fun j=>(z j:ℚ):=funext fun j=>(hz j).symm
 refine ⟨centeredWeight v n z,?_⟩
 rw [hco]
 funext m
 unfold T
 rw [weighted_int,embed_enc]
#print axioms T_int
end AtlasD6ActualIntegerSpectral
