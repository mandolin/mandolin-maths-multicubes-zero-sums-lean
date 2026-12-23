import D6CleanActualRecurrence
namespace AtlasD6ActualNuRec
open AtlasD6ActualRecurrence AtlasD6ActualSixNu AtlasD6ActualSpectrumPair AtlasD6PhysicalTauBinding AtlasD6PhysicalTau AtlasD6NuLinear AtlasD6NuRead AtlasD6PhysicalPairLaw AtlasSixBridge AtlasEmbed AtlasRaw137 D6ActualJbase
lemma dec_sub (a b:W):decode (a-b)=decode a-decode b := by
 apply enc_inj
 rw [enc_decode,enc_sub',enc_decode,enc_decode]
theorem tt_rec (v:Fin 137→ℤ)(j:Fin 4)(i:Fin 16):
 tt v j (w3 v j) i=scalar (fc v j)*tt v j (w2 v j) i-scalar (fB v j)*tt v j (w1 v j) i+scalar (fa v j)*tt v j (w0 v) i := by
 unfold tt
 simp only [tau_is_physical,scalarTLanes,w3_rec]
 ring
theorem nu_rec (v:Fin 137→ℤ)(j:Fin 4):
 Nu v (tt v j (w3 v j))=fc v j*Nu v (tt v j (w2 v j))-fB v j*Nu v (tt v j (w1 v j))+fa v j*Nu v (tt v j (w0 v)) := by
 unfold Nu actualNu
 rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro i _
 rw [tt_rec]
 rw [mul_add,mul_sub]
 simp only [dec_add,dec_sub,Pi.add_apply,Pi.sub_apply]
 rw [show _ * (scalar (fc v j)*tt v j (w2 v j) i)=scalar (fc v j)*(_*tt v j (w2 v j) i) by ring,
     show _ * (scalar (fB v j)*tt v j (w1 v j) i)=scalar (fB v j)*(_*tt v j (w1 v j) i) by ring,
     show _ * (scalar (fa v j)*tt v j (w0 v) i)=scalar (fa v j)*(_*tt v j (w0 v) i) by ring]
 simp only [dec_scalar,Pi.smul_apply,smul_eq_mul]
 ring
#print axioms tt_rec
#print axioms nu_rec
end AtlasD6ActualNuRec