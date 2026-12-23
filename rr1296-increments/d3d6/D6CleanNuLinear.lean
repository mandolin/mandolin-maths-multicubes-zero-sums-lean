import D6CleanPhysicalTauBinding
namespace AtlasD6NuLinear
open AtlasSixBridge AtlasD6NuRead AtlasEmbed AtlasRaw137 AtlasD6PhysicalPairLaw
lemma dec_add (a b:W):decode (a+b)=decode a+decode b := by
 apply enc_inj
 rw [enc_decode,enc_add,enc_decode,enc_decode]
lemma dec_scalar (c:ℚ)(a:W):decode (scalar c*a)=c•decode a := by
 apply enc_inj
 rw [enc_decode,enc_smul,enc_decode]
lemma nu_add (v:Fin 137→ℤ)(C X Y:Fin 16→W):actualNu v C (X+Y)=actualNu v C X+actualNu v C Y := by
 unfold actualNu
 simp only [Pi.add_apply,mul_add,dec_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma nu_scale (v:Fin 137→ℤ)(C X:Fin 16→W)(c:ℚ):
 actualNu v C (fun i=>scalar c*X i)=c*actualNu v C X := by
 unfold actualNu
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 rw [show C i*(scalar c*X i)=scalar c*(C i*X i) by ring, dec_scalar]
 simp [Pi.smul_apply,smul_eq_mul]
 ring
#print axioms nu_add
#print axioms nu_scale
end AtlasD6NuLinear