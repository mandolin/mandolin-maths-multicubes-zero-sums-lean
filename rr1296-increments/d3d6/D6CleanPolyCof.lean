import D6CleanPolyJ
namespace AtlasD6PolyCof
open AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyTape AtlasD6PolyJ AtlasD6RelativeMap AtlasD6RingMap AtlasD6PhysicalPairLaw AtlasD6ActualSixNu AtlasD6ActualSpectrumPair AtlasD6ActualCofWitness AtlasD6ActualStartupUnit AtlasD6ActualStartupValues AtlasD6PhysicalTau AtlasRaw137 AtlasSixBridge AtlasEmbed D6ActualJbase D6Tag1ActualUpperPorts
noncomputable section
def ptt (j:Fin 4)(X:Fin 16→WP):Fin 16→WP:=tauTape pD j X
def pss (j:Fin 4)(X:Fin 16→WP):Fin 16→WP:=pD j.val • X
lemma evalTT (v:Fin 137→ℤ)(j:Fin 4)(X:Fin 16→WP):
 workMap (readEval (embed v))∘ptt j X=tt v j (workMap (readEval (embed v))∘X) := by
 unfold ptt tt tauTape
 rw [mulAt_map,evalD]
 congr 1
 funext i
 simp [rootTape,Function.comp_def]
lemma evalSS (v:Fin 137→ℤ)(j:Fin 4)(X:Fin 16→WP):
 workMap (readEval (embed v))∘pss j X=ss v j (workMap (readEval (embed v))∘X) := by
 unfold pss ss
 rw [AtlasD6RelativeMap.smul_map]
 rw [show workMap (readEval (embed v)) (pD j.val)=(normInputs (embed v)).2.1 j.val from congrFun (evalD v) j.val]
lemma evalZero (v:Fin 137→ℤ):workMap (readEval (embed v))∘(0:Fin 16→WP)=0 := by funext i;simp
def pUnit (j:Fin 6):WP:=enc (fun i=>if i=j then 1 else 0)
lemma evalUnit (v:Fin 137→ℤ)(j:Fin 6):workMap (readEval (embed v)) (pUnit j)=enc (unitOld j) := by
 unfold pUnit unitOld
 rw [work_enc]
 congr 1
 funext i
 by_cases h:i=j <;> simp [vecMap,h]
def pB :P:=16*pNu tapeW0
def pBU:P:=16*pNu (pUnit 1 • tapeW0)
def pBI:P:=16*pNu (pUnit 3 • tapeW0)
def peU:P:=4096*(pNu (pUnit 1 • tapeW0)*pQval (pUnit 1 • tapeW0) (pUnit 1 • tapeW0) tapeW0 (pUnit 2 • tapeW0) 0+
 pNu tapeW0*pQval (pUnit 1 • tapeW0) (pUnit 2 • tapeW0) tapeW0 ((2:WP) • tapeW0) 0)
def peI:P:=256*pQval (pUnit 3 • tapeW0) (pUnit 3 • tapeW0) tapeW0 ((-1:WP) • tapeW0) 0
lemma evalB (v:Fin 137→ℤ):readEval (embed v) pB=b v := by rw [pB,map_mul,map_ofNat,evalNu,evalTapeW0];rfl
lemma evalBU (v:Fin 137→ℤ):readEval (embed v) pBU=bU v := by
 rw [pBU,map_mul,map_ofNat,evalNu,AtlasD6RelativeMap.smul_map,evalUnit,evalTapeW0];rfl
lemma evalBI (v:Fin 137→ℤ):readEval (embed v) pBI=bI v := by
 rw [pBI,map_mul,map_ofNat,evalNu,AtlasD6RelativeMap.smul_map,evalUnit,evalTapeW0];rfl
lemma evaleU (v:Fin 137→ℤ):readEval (embed v) peU=eU v := by
 simp only [peU,eU,map_mul,map_add,map_ofNat,evalNu,evalQval,AtlasD6RelativeMap.smul_map,evalUnit,evalTapeW0,evalZero,u,u2]
lemma evaleI (v:Fin 137→ℤ):readEval (embed v) peI=eI v := by
 simp only [peI,eI,map_mul,map_ofNat,map_neg,map_one,evalQval,AtlasD6RelativeMap.smul_map,evalUnit,evalTapeW0,evalZero,ii]
def pCofs:CofInputScalars P:=
 ⟨pR,pQ,fun j=>pNu (ptt j (tapeW1 j)),fun j=>pNu (ptt j tapeW0),fun j=>pNu (tapeW1 j),fun _=>pNu tapeW0,
 fun j=>pNu (ptt j (tapeW2 j)),fun j=>pNu (ptt j (tapeW3 j)),
 fun j=> ![ pQval (ptt j (tapeW1 j)) (ptt j (tapeW1 j)) (tapeW1 j) (pss j (tapeW1 j)) 0,
 pQval (ptt j (tapeW1 j)) (ptt j tapeW0) (tapeW1 j) (pss j tapeW0) 0,
 pQval (ptt j tapeW0) (ptt j tapeW0) tapeW0 (pss j tapeW0) 0,
 pQval (tapeW1 j) (ptt j (tapeW1 j)) tapeW0 (ptt j (tapeW2 j)) (ptt j (tapeS1 j)),
 pQval (tapeW1 j) (ptt j (tapeW2 j)) tapeW0 (ptt j (tapeW3 j)) (ptt j (tapeS2 j)),
 pQval (tapeW1 j) (ptt j tapeW0) tapeW0 (ptt j (tapeW1 j)) 0]⟩
def mapCofs {R S:Type*}(f:R→S)(c:CofInputScalars R):CofInputScalars S:=
 ⟨f c.R,f c.q,f∘c.mu,f∘c.sig,f∘c.lam,f∘c.b,f∘c.t2,f∘c.t3,fun j=>f∘c.Q j⟩
theorem evalCofs (v:Fin 137→ℤ):mapCofs (readEval (embed v)) pCofs=cofs v := by
 simp only [mapCofs,pCofs,cofs,CofInputScalars.mk.injEq]
 refine ⟨evalR _,pQ_eval _,?_,?_,?_,?_,?_,?_,?_⟩
 · funext j
   simp only [Function.comp_apply,evalNu,evalTT,evalTapeW1]
 · funext j
   simp only [Function.comp_apply,evalNu,evalTT,evalTapeW0]
 · funext j
   simp only [Function.comp_apply,evalNu,evalTapeW1]
 · funext j
   simp only [Function.comp_apply,evalNu,evalTapeW0]
 · funext j
   simp only [Function.comp_apply,evalNu,evalTT,evalTapeW2]
 · funext j
   simp only [Function.comp_apply,evalNu,evalTT,evalTapeW3]
 · funext j i
   fin_cases i
   · change readEval (embed v) (pQval (ptt j (tapeW1 j)) (ptt j (tapeW1 j)) (tapeW1 j) (pss j (tapeW1 j)) 0)=_
     simp only [evalQval,evalTT,evalSS,evalTapeW1,evalZero]
     rfl
   · change readEval (embed v) (pQval (ptt j (tapeW1 j)) (ptt j tapeW0) (tapeW1 j) (pss j tapeW0) 0)=_
     simp only [evalQval,evalTT,evalSS,evalTapeW1,evalTapeW0,evalZero]
     rfl
   · change readEval (embed v) (pQval (ptt j tapeW0) (ptt j tapeW0) tapeW0 (pss j tapeW0) 0)=_
     simp only [evalQval,evalTT,evalSS,evalTapeW0,evalZero]
     rfl
   · change readEval (embed v) (pQval (tapeW1 j) (ptt j (tapeW1 j)) tapeW0 (ptt j (tapeW2 j)) (ptt j (tapeS1 j)))=_
     simp only [evalQval,evalTT,evalTapeW1,evalTapeW0,evalTapeW2,evalTapeS1]
     rfl
   · change readEval (embed v) (pQval (tapeW1 j) (ptt j (tapeW2 j)) tapeW0 (ptt j (tapeW3 j)) (ptt j (tapeS2 j)))=_
     simp only [evalQval,evalTT,evalTapeW1,evalTapeW0,evalTapeW2,evalTapeW3,evalTapeS2]
     rfl
   · change readEval (embed v) (pQval (tapeW1 j) (ptt j tapeW0) tapeW0 (ptt j (tapeW1 j)) 0)=_
     simp only [evalQval,evalTT,evalTapeW1,evalTapeW0,evalZero]
     rfl
#print axioms evaleU
#print axioms evalCofs
end
end AtlasD6PolyCof