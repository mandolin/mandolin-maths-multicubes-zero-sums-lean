import D6CleanRelativeMap
namespace AtlasD6PolyNu
open AtlasD6GenericStart AtlasD6PolyQ AtlasD6RingMap AtlasD6StartMap AtlasD6RelativeMap AtlasSixBridge AtlasRaw137 AtlasEmbed D6Tag1DnormActual AtlasD6NuCombine AtlasD6NuRead AtlasD6PhysicalPairLaw
noncomputable section
abbrev WP := D6ActualJbase.WorkSix P
def pD (i:Nat):WP:=scalar (pDelta i)
def pUP (i:Fin 16):WP:=enc (pU i)
def pNorm:Fin 6→P:=decode pNO.1
def pRel:Fin 16→WP:=actualL pD 4 pUP
def pCC:Fin 16→WP:=enc (AtlasSix.barOf pNorm) • pRel
lemma evalD (v:Fin 137→ℤ):workMap (readEval (embed v))∘pD=(normInputs (embed v)).2.1:=by
 funext i
 simp only [Function.comp_apply,pD,work_scalar]
 rw [show readEval (embed v) (pDelta i)=_ from congrFun (evalDelta (embed v)) i]
 rfl
lemma evalUP (v:Fin 137→ℤ):workMap (readEval (embed v))∘pUP=Uphys v:=by
 funext i
 simp only [Function.comp_apply,pUP,work_enc,Uphys]
 exact congrArg enc (congrFun (evalU (embed v)) i)
lemma evalNorm (v:Fin 137→ℤ):vecMap (readEval (embed v)) pNorm=actualN (embed v):=by
 unfold pNorm actualN
 rw [←work_decode]
 exact congrArg decode (congrArg Prod.fst (pNO_eval (embed v)))
lemma evalRel (v:Fin 137→ℤ):workMap (readEval (embed v))∘pRel=actualRelativeL (embed v):=by
 unfold pRel actualRelativeL
 rw [L_map,evalD,evalUP];rfl
lemma evalCC (v:Fin 137→ℤ):workMap (readEval (embed v))∘pCC=Cphysical v:=by
 unfold pCC Cphysical
 rw [AtlasD6RelativeMap.smul_map,work_enc,bar_map,evalNorm,evalRel]
def pNu (X:Fin 16→WP):P:=∑ i:Fin 16,pDs i.val*decode (pCC i*X i) 0
theorem evalNu (v:Fin 137→ℤ)(X:Fin 16→WP):
 readEval (embed v) (pNu X)=Nu v (workMap (readEval (embed v))∘X) := by
 unfold pNu Nu actualNu
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw [map_mul,show readEval (embed v) (pDs i.val)=_ from congrFun (evalDs (embed v)) i.val]
 rw [show readEval (embed v) (decode (pCC i*X i) 0)=decode (workMap (readEval (embed v)) (pCC i*X i)) 0 from (congrFun (work_decode _ _) 0).symm,map_mul]
 rw [show workMap (readEval (embed v)) (pCC i)=Cphysical v i from congrFun (evalCC v) i]
 rfl
#print axioms evalCC
#print axioms evalNu
end
end AtlasD6PolyNu