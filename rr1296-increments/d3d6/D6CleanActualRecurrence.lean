import D6CleanActualSixNu
namespace AtlasD6ActualRecurrence
open AtlasD6ActualSpectrumPair AtlasD6PhysicalRead AtlasD6PhysicalAux AtlasD6PhysicalProduction AtlasSixBridge AtlasRaw137 AtlasEmbed AtlasD6Aux
lemma enc_sub' (a b:Fin 6→ℚ):enc (a-b)=enc a-enc b := by
 apply eq_sub_of_add_eq
 rw [←enc_add,sub_add_cancel]
lemma weighted_lin (ds:Nat→ℚ)(X:Fin 16→Fin 6→ℚ)(c:ℚ)(n:Nat)(a b e:Fin (n+1)→ℚ)(A B C:ℚ)(m:Fin 16):
 weightedTape ds X c n (fun i=>A*a i-B*b i+C*e i) m =
 A•weightedTape ds X c n a m - B•weightedTape ds X c n b m+C•weightedTape ds X c n e m := by
 funext k
 simp only [weightedTape,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
 rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro i _
 ring
noncomputable def fc (v:Fin 137→ℤ)(j:Fin 4) := (AtlasCofSpectral.rawF (embed v) (exactStart (embed v)).r j).c
noncomputable def fB (v:Fin 137→ℤ)(j:Fin 4) := (exactStart (embed v)).r*(AtlasCofSpectral.rawF (embed v) (exactStart (embed v)).r j).B
noncomputable def fa (v:Fin 137→ℤ)(j:Fin 4) := (exactStart (embed v)).r*(AtlasCofSpectral.rawF (embed v) (exactStart (embed v)).r j).a
theorem w3_rec (v:Fin 137→ℤ)(j:Fin 4)(i:Fin 16):
 w3 v j i=scalar (fc v j)*w2 v j i-scalar (fB v j)*w1 v j i+scalar (fa v j)*w0 v i := by
 unfold w3 w2 w1 w0 T
 unfold V3Array v3Reg
 change enc (weightedTape (srcDs (embed v) (exactStart (embed v)).r) (rawK v) (exactStart (embed v)).c 80
    (fun k=>fc v j*V2Array (embed v) (exactStart (embed v)).r j k-fB v j*AtlasCofSpectral.srcW (embed v) (exactStart (embed v)).r j.succ k+fa v j*AtlasCofSpectral.srcW (embed v) (exactStart (embed v)).r 0 k) i)=_
 rw [weighted_lin,enc_add,enc_sub',enc_smul,enc_smul,enc_smul]
#print axioms weighted_lin
#print axioms w3_rec
end AtlasD6ActualRecurrence