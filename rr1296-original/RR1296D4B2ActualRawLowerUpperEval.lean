import RR1296D4B2ActualRawPrincipalStartup
import RR1296D4B2ActualSpecialURead
namespace RR1296D4B2ActualRawLowerUpperEval
open AtlasEmbed AtlasIntegralBasis RR1296D4B2ActualPiOrderBasis RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiPrincipalRow RR1296D4B2ActualScalarEll RR1296D4B2ActualRawWitnessCompleteStart RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualRawPrincipalStartup RR1296D4B2ActualCenteredOrderMul AtlasMaskTensor Module Matrix
open scoped BigOperators
variable {O T K:Type*}[CommRing O][CommRing T][CommRing K]
lemma actual_centerMon_lower (v:Fin 137→ℤ)(z:Fin 4→T)(ev:T→+*K)(hz:∀j,ev (z j)=(tInput v j:K))(a:Fin 16):
 ev (centerMon z a)=(AtlasDyadic.actInt (tInput v) a:K) := by
 unfold centerMon centerBits AtlasDyadic.actInt bit
 rw [map_prod,Int.cast_prod]
 apply Finset.prod_congr rfl
 intro i _
 split_ifs <;> simp [hz]
lemma actual_raw_z_upper_read (v:Fin 137→ℤ)(p:O)(P:T)(z:Fin 4→T)(ev:O→+*K)(evU:T→+*K)
 (hp:ev p=evU P)(hz:∀j,evU (z j)=(tInput v j:K))(he1:e1Int v=1):
 ev (piEval p (zInt v))=evU (1+centerEval P z (newA v)) := by
 unfold zInt
 rw [he1,one_smul,piEval_add,piEval_one,map_add,map_one,map_add,map_one]
 congr 1
 unfold centerEval devInt
 simp only [piEval,map_sum,map_mul,map_intCast,map_pow,←hp,actual_centerMon_lower v z evU hz,Int.cast_sum,Int.cast_mul]
 simp_rw [Finset.sum_mul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro j _
 apply Finset.sum_congr rfl;intro i _
 ring
#print axioms actual_raw_z_upper_read
end RR1296D4B2ActualRawLowerUpperEval

