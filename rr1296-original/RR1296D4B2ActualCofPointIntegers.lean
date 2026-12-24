import RR1296D4B2ActualSameQNuSpecialized
import D6CleanActualCofWitness
namespace RR1296D4B2ActualCofPointIntegers
open AtlasD6ActualCofWitness AtlasD6ActualSpectrumPair AtlasD6ActualSixNu AtlasD6PhysicalPairLaw AtlasEmbed AtlasRaw137 AtlasCofSpectral D6Tag1ActualUpperPorts GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum GammaActualRawAST.IntegralTower137 RR1296D4B2ActualSpectralWitness
noncomputable def actualPoint (v:Fin 137→ℤ)(j:Fin 4):ℚ×ℚ×ℚ :=
 let b:=GammaActualRawAST.Cof137.readBlock (fun i=>(v i:ℚ)) j
 pointCoors (Rphys v) b (valFactor (Rphys v) (factorK j) b).d ((cofs v).mu j) ((cofs v).sig j) ((cofs v).lam j)
def integerPoint (v:Fin 137→ℤ)(j:Fin 4)(m n:ℤ):ℤ×ℤ×ℤ :=
 (rInt v*v (blockIdx j 2)*m,v (blockIdx j 3)*n,rInt v*v (blockIdx j 4)*m)
lemma actual_block_integer (v:Fin 137→ℤ)(j:Fin 4)(k:Fin 7)(hk:k≠0∧k≠1):inputEmbed (fun i=>(v i:ℚ)) (phaseIndex j k)=(v (blockIdx j k):ℚ) := by
 rw [←block_entry v j k]
 change AtlasRaw137.readBlock (embed v) j k=_
 rw [embed_block]
 simp [blockInt,hk.1,hk.2]
lemma actual_point_integer (v:Fin 137→ℤ)(j:Fin 4)(m n:ℤ)(hf:rawF (embed v) (exactStart (embed v)).r=fs)
 (hm:16*Nu v (tt v j (w1 v j))=(m:ℚ))(hn:16*Nu v (w1 v j)=(n:ℚ)):
 actualPoint v j=((((integerPoint v j m n).1:ℤ):ℚ),(((integerPoint v j m n).2.1:ℤ):ℚ),(((integerPoint v j m n).2.2:ℤ):ℚ)) := by
 have hd:(valFactor (Rphys v) (factorK j) (GammaActualRawAST.Cof137.readBlock (fun i=>(v i:ℚ)) j)).d=0 := by rw [←fact_eq v j,hf];rfl
 dsimp only [actualPoint]
 rw [hd]
 dsimp [pointCoors,cofs]
 have H2:=actual_block_integer v j 2 (by decide)
 have H3:=actual_block_integer v j 3 (by decide)
 have H4:=actual_block_integer v j 4 (by decide)
 simp only [GammaActualRawAST.Cof137.readBlock,H2,H3,H4,Rphys,r_exact,integerPoint,Int.cast_mul]
 simp only [zero_mul,mul_zero,sub_zero]
 rw [show 16*((rInt v:ℚ)*(v (blockIdx j 2):ℚ)*Nu v (tt v j (w1 v j)))=(rInt v:ℚ)*(v (blockIdx j 2):ℚ)*(16*Nu v (tt v j (w1 v j))) by ring,
     show 16*((v (blockIdx j 3):ℚ)*Nu v (w1 v j))=(v (blockIdx j 3):ℚ)*(16*Nu v (w1 v j)) by ring,
     show 16*((rInt v:ℚ)*(v (blockIdx j 4):ℚ)*Nu v (tt v j (w1 v j)))=(rInt v:ℚ)*(v (blockIdx j 4):ℚ)*(16*Nu v (tt v j (w1 v j))) by ring,hm,hn]
#print axioms actual_point_integer
end RR1296D4B2ActualCofPointIntegers





