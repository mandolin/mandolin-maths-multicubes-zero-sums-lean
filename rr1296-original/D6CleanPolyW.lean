import D6CleanPolyNu
import D6ActualStageNaturality
namespace AtlasD6PolyW
open AtlasD6GenericStart AtlasD6PolyQ AtlasD6StartMap AtlasD6RingMap AtlasD6PolyNu AtlasD6ActualSpectrumPair AtlasCofSpectral AtlasD6PhysicalRead AtlasD6PhysicalAux AtlasD6PhysicalProduction AtlasRaw137 AtlasSixBridge AtlasEmbed D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
noncomputable section
def pBlock (j:Fin 4):Block P:=⟨vBlock vars j 0,vBlock vars j 1,vBlock vars j 2,vBlock vars j 3,vBlock vars j 4,vBlock vars j 5,vBlock vars j 6⟩
def pF (j:Fin 4):Fact P:=valFactor pR (factorK j) (pBlock j)
lemma evalF (v:Fin 137→ℤ)(j:Fin 4):mapFact (readEval v) (pF j)=rawF v (exactStart v).r j := by
 unfold pF pBlock rawF valFactor mapFact blockCast blockOf
 have er:=evalR v
 change MvPolynomial.eval (fun i=>(v i:ℚ)) pR=(exactStart v).r at er
 by_cases h:j.val=3 <;> simp [vBlock,vars,readEval,er,factorK,h]
lemma eNat (v:Fin 137→ℤ)(n:Nat)(hn:n<82):
 readEval v (pE vars pR ⟨n,hn⟩)=tot (exactStart v).r (newtonReg (exactStart v).r (trace4 (exactStart v).r (rawF v (exactStart v).r)) n) := by
 rw [pE_eval,evalR,srcE_old_exact]
def pExtra (sh:Fin 4→Nat)(n:Fin 81):P :=
 ∑ i:Fin (n.val+1), ((-1:P)^i.val*∏ j:Fin 4,momAt pR (pF j) (i.val+sh j))*pE vars pR ⟨n.val-i.val,by omega⟩
lemma evalExtra (v:Fin 137→ℤ)(sh:Fin 4→Nat)(n:Fin 81):
 readEval v (pExtra sh n)=physicalExtraShift (exactStart v).r (rawF v (exactStart v).r) sh n.val := by
 unfold pExtra physicalExtraShift
 rw [map_sum]
 apply Finset.sum_congr rfl;intro i _
 simp only [map_mul,map_pow,map_neg,map_one,map_prod,actual_momAt_map,evalF,evalR,eNat]
def pW0 :Fin 81→P:=pExtra (shAt 0 0)
def pW1 (j:Fin 4):Fin 81→P:=pExtra (shAt j 1)
def pW2 (j:Fin 4):Fin 81→P:=pExtra (shAt j 2)
def pW3 (j:Fin 4):Fin 81→P:=pExtra (shAt j 3)
lemma evalW0 (v:Fin 137→ℤ):readEval v∘pW0=srcW v (exactStart v).r 0 := by
 funext i;exact (evalExtra v _ i).trans (srcW0_shift v _ 0 i).symm
lemma evalW1 (v:Fin 137→ℤ)(j:Fin 4):readEval v∘pW1 j=srcW v (exactStart v).r j.succ := by
 funext i;exact (evalExtra v _ i).trans (srcW1_shift v _ j i).symm
lemma evalW2 (v:Fin 137→ℤ)(j:Fin 4):readEval v∘pW2 j=V2Array v (exactStart v).r j := by
 funext i;exact (evalExtra v _ i).trans (V2Array_exact v _ j i).symm
lemma evalW3 (v:Fin 137→ℤ)(j:Fin 4):readEval v∘pW3 j=V3Array v (exactStart v).r j := by
 funext i;exact (evalExtra v _ i).trans (V3Array_exact v _ j i).symm
#print axioms evalW0
#print axioms evalW3
end
end AtlasD6PolyW
