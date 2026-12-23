import D6CleanPolyW
namespace AtlasD6PolyTape
open AtlasD6GenericStart AtlasD6PolyQ AtlasD6StartMap AtlasD6RingMap AtlasD6PolyNu AtlasD6PolyW AtlasD6ActualSpectrumPair AtlasCofSpectral AtlasD6PhysicalRead AtlasD6PhysicalAux AtlasD6PhysicalProduction AtlasD6Aux AtlasRaw137 AtlasSixBridge AtlasEmbed
variable {R S:Type*}[CommRing R][CommRing S]
lemma co80Map (φ:R→+*S)(a:Fin 81→R)(i:Nat):φ (coef80 a i)=coef80 (φ∘a) i := by unfold coef80;split <;> simp
lemma co81Map (φ:R→+*S)(a:Fin 82→R)(i:Nat):φ (coef81 a i)=coef81 (φ∘a) i := by unfold coef81;split <;> simp
lemma sremMap (φ:R→+*S)(a b c d:Fin 81→R)(e:Fin 82→R)(i:Nat):
 φ (sremReg a b c d e i)=sremReg (φ∘a) (φ∘b) (φ∘c) (φ∘d) (φ∘e) i := by
 induction i using Nat.strong_induction_on with
 | h i ih=>
  rw [sremReg,sremReg,map_sub,map_sum,map_sum]
  congr 1
  · apply Finset.sum_congr rfl;intro j _
    simp only [map_sub,map_mul,co80Map]
  · apply Finset.sum_congr rfl;intro j _
    rw [map_mul,ih _ j.isLt,co81Map]
noncomputable section
def pS1 (j:Fin 4)(i:Fin 80):P:=sremReg (pW1 j) (pW1 j) pW0 (pW2 j) (pE vars pR) i.val
def pS2 (j:Fin 4)(i:Fin 80):P:=sremReg (pW1 j) (pW2 j) pW0 (pW3 j) (pE vars pR) i.val
lemma evalE (v:Fin 137→ℤ):readEval v∘pE vars pR=srcE v (exactStart v).r := by funext i;rw [Function.comp_apply,pE_eval,evalR]
lemma evalS1 (v:Fin 137→ℤ)(j:Fin 4):readEval v∘pS1 j=S1Array v (exactStart v).r j := by
 funext i
 simp only [Function.comp_apply,pS1,sremMap,evalW1,evalW0,evalW2,evalE,S1Array]
lemma evalS2 (v:Fin 137→ℤ)(j:Fin 4):readEval v∘pS2 j=S2Array v (exactStart v).r j := by
 funext i
 simp only [Function.comp_apply,pS2,sremMap,evalW1,evalW0,evalW2,evalW3,evalE,S2Array]
def pWeighted (n:Nat)(co:Fin (n+1)→P)(m:Fin 16):Fin 6→P:=
 ∑ i:Fin (n+1),(co i*pC^(n-i.val)) • AtlasXorPower.powerTape AtlasSix.mul pDs pK i.val m
lemma evalWeighted (v:Fin 137→ℤ)(n:Nat)(co:Fin (n+1)→P)(m:Fin 16):
 vecMap (readEval (embed v)) (pWeighted n co m)=weightedTape (srcDs (embed v) (exactStart (embed v)).r) (rawK v) (exactStart (embed v)).c n (readEval (embed v)∘co) m := by
 funext k
 unfold pWeighted weightedTape vecMap
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,map_pow,Function.comp_apply,evalC]
 apply Finset.sum_congr rfl
 intro i _
 have h:=powerTape_map (readEval (embed v)) pDs pK i.val
 rw [evalDs,evalK] at h
 congr 1
 exact congrFun (congrFun h m) k
def pTape (n:Nat)(co:Fin (n+1)→P)(i:Fin 16):WP:=enc (pWeighted n co i)
lemma evalTape (v:Fin 137→ℤ)(n:Nat)(co:Fin (n+1)→P):
 workMap (readEval (embed v))∘pTape n co=T v n (readEval (embed v)∘co) := by
 funext i
 simp only [Function.comp_apply,pTape,work_enc,evalWeighted,T]
def tapeW0 := pTape 80 pW0
def tapeW1 (j:Fin 4):=pTape 80 (pW1 j)
def tapeW2 (j:Fin 4):=pTape 80 (pW2 j)
def tapeW3 (j:Fin 4):=pTape 80 (pW3 j)
def tapeS1 (j:Fin 4):=pTape 79 (pS1 j)
def tapeS2 (j:Fin 4):=pTape 79 (pS2 j)
lemma evalTapeW0 (v:Fin 137→ℤ):workMap (readEval (embed v))∘tapeW0=w0 v := by rw [tapeW0,evalTape,evalW0];rfl
lemma evalTapeW1 (v:Fin 137→ℤ)(j:Fin 4):workMap (readEval (embed v))∘tapeW1 j=w1 v j := by rw [tapeW1,evalTape,evalW1];rfl
lemma evalTapeW2 (v:Fin 137→ℤ)(j:Fin 4):workMap (readEval (embed v))∘tapeW2 j=w2 v j := by rw [tapeW2,evalTape,evalW2];rfl
lemma evalTapeW3 (v:Fin 137→ℤ)(j:Fin 4):workMap (readEval (embed v))∘tapeW3 j=w3 v j := by rw [tapeW3,evalTape,evalW3];rfl
lemma evalTapeS1 (v:Fin 137→ℤ)(j:Fin 4):workMap (readEval (embed v))∘tapeS1 j=e1 v j := by rw [tapeS1,evalTape,evalS1];rfl
lemma evalTapeS2 (v:Fin 137→ℤ)(j:Fin 4):workMap (readEval (embed v))∘tapeS2 j=e2 v j := by rw [tapeS2,evalTape,evalS2];rfl
#print axioms evalTapeW0
#print axioms evalTapeS2
end
end AtlasD6PolyTape