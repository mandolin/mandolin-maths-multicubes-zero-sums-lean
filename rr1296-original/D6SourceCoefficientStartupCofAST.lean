import D6SourceCoefficientStartupNuJAST
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart AtlasD6PolyQ AtlasD6StartMap AtlasD6RingMap AtlasD6DnormMap AtlasD6PolyNu AtlasD6PolyW AtlasD6PolyTape AtlasD6PolyJ AtlasD6PolyCof AtlasD6JMap AtlasD6RelativeMap AtlasJbaseFinal AtlasD6PhysicalPairLaw AtlasD6ActualSpectrumPair AtlasCofSpectral AtlasD6PhysicalTau AtlasD6ActualCofWitness AtlasD6ActualStartupUnit AtlasD6ActualStartupValues
open AtlasRaw137 AtlasSixBridge D6Tag1DnormActual D6ActualJbase D6Tag1ActualUpperPorts
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def ttAST (f:P→+*B)(j:Fin 4)(X:Fin 16→WorkSix B):Fin 16→WorkSix B:=tauTape (dWorkAST f) j X
def ssAST (f:P→+*B)(j:Fin 4)(X:Fin 16→WorkSix B):Fin 16→WorkSix B:=dWorkAST f j.val • X
def unitAST (j:Fin 6):WorkSix B:=enc (fun i=>if i=j then 1 else 0)
theorem tt_map (f:P→+*B)(j:Fin 4)(X:Fin 16→WP):
 workMap f∘ptt j X=ttAST f j (workMap f∘X):=by
 unfold ptt ttAST tauTape
 rw [mulAt_map,dwork_map]
 congr 1
 funext i
 simp [rootTape,Function.comp_def]
theorem ss_map (f:P→+*B)(j:Fin 4)(X:Fin 16→WP):
 workMap f∘pss j X=ssAST f j (workMap f∘X):=by
 unfold pss ssAST
 rw [AtlasD6RelativeMap.smul_map]
 rw [show workMap f (pD j.val)=dWorkAST f j.val from congrFun (dwork_map f) j.val]
theorem unit_map (f:P→+*B)(j:Fin 6):workMap f (pUnit j)=unitAST j:=by
 unfold pUnit unitAST
 rw [work_enc]
 congr 1
 funext i
 by_cases h:i=j <;> simp [vecMap,h]
theorem zero_tape_map (f:P→+*B):workMap f∘(0:Fin 16→WP)=0:=by funext i;simp
def bAST (f:P→+*B):B:=16*nuAST f (tapeW0AST f)
def bUAST (f:P→+*B):B:=16*nuAST f (unitAST (B:=B) 1 • tapeW0AST f)
def bIAST (f:P→+*B):B:=16*nuAST f (unitAST (B:=B) 3 • tapeW0AST f)
def euAST (f:P→+*B):B:=4096*(nuAST f (unitAST (B:=B) 1 • tapeW0AST f)*qvalAST f (unitAST (B:=B) 1 • tapeW0AST f) (unitAST (B:=B) 1 • tapeW0AST f) (tapeW0AST f) (unitAST (B:=B) 2 • tapeW0AST f) 0+
 nuAST f (tapeW0AST f)*qvalAST f (unitAST (B:=B) 1 • tapeW0AST f) (unitAST (B:=B) 2 • tapeW0AST f) (tapeW0AST f) ((2:WorkSix B)•tapeW0AST f) 0)
def eiAST (f:P→+*B):B:=256*qvalAST f (unitAST (B:=B) 3 • tapeW0AST f) (unitAST (B:=B) 3 • tapeW0AST f) (tapeW0AST f) ((-1:WorkSix B)•tapeW0AST f) 0
theorem b_map (f:P→+*B):f pB=bAST f:=by rw [pB,map_mul,map_ofNat,nu_map,tapeW0_map];rfl
theorem bu_map (f:P→+*B):f pBU=bUAST f:=by
 rw [pBU,map_mul,map_ofNat,nu_map,AtlasD6RelativeMap.smul_map,unit_map,tapeW0_map];rfl
theorem bi_map (f:P→+*B):f pBI=bIAST f:=by
 rw [pBI,map_mul,map_ofNat,nu_map,AtlasD6RelativeMap.smul_map,unit_map,tapeW0_map];rfl
theorem eu_map (f:P→+*B):f peU=euAST f:=by
 simp only [peU,euAST,map_mul,map_add,map_ofNat,nu_map,qval_map,AtlasD6RelativeMap.smul_map,unit_map,tapeW0_map,zero_tape_map]
theorem ei_map (f:P→+*B):f peI=eiAST f:=by
 simp only [peI,eiAST,map_mul,map_ofNat,map_neg,map_one,qval_map,AtlasD6RelativeMap.smul_map,unit_map,tapeW0_map,zero_tape_map]
def cofAST (f:P→+*B):CofInputScalars B:=
 ⟨rAST f,qAST f,fun j=>nuAST f (ttAST f j (tapeW1AST f j)),fun j=>nuAST f (ttAST f j (tapeW0AST f)),fun j=>nuAST f (tapeW1AST f j),fun _=>nuAST f (tapeW0AST f),
 fun j=>nuAST f (ttAST f j (tapeW2AST f j)),fun j=>nuAST f (ttAST f j (tapeW3AST f j)),
 fun j=> ![ qvalAST f (ttAST f j (tapeW1AST f j)) (ttAST f j (tapeW1AST f j)) (tapeW1AST f j) (ssAST f j (tapeW1AST f j)) 0,
 qvalAST f (ttAST f j (tapeW1AST f j)) (ttAST f j (tapeW0AST f)) (tapeW1AST f j) (ssAST f j (tapeW0AST f)) 0,
 qvalAST f (ttAST f j (tapeW0AST f)) (ttAST f j (tapeW0AST f)) (tapeW0AST f) (ssAST f j (tapeW0AST f)) 0,
 qvalAST f (tapeW1AST f j) (ttAST f j (tapeW1AST f j)) (tapeW0AST f) (ttAST f j (tapeW2AST f j)) (ttAST f j (tapeS1AST f j)),
 qvalAST f (tapeW1AST f j) (ttAST f j (tapeW2AST f j)) (tapeW0AST f) (ttAST f j (tapeW3AST f j)) (ttAST f j (tapeS2AST f j)),
 qvalAST f (tapeW1AST f j) (ttAST f j (tapeW0AST f)) (tapeW0AST f) (ttAST f j (tapeW1AST f j)) 0]⟩
theorem cof_map (f:P→+*B):mapCofs f pCofs=cofAST f:=by
 simp only [mapCofs,pCofs,cofAST,CofInputScalars.mk.injEq]
 refine ⟨r_map _,q_map _,?_,?_,?_,?_,?_,?_,?_⟩
 · funext j;simp only [Function.comp_apply,nu_map,tt_map,tapeW1_map]
 · funext j;simp only [Function.comp_apply,nu_map,tt_map,tapeW0_map]
 · funext j;simp only [Function.comp_apply,nu_map,tapeW1_map]
 · funext j;simp only [Function.comp_apply,nu_map,tapeW0_map]
 · funext j;simp only [Function.comp_apply,nu_map,tt_map,tapeW2_map]
 · funext j;simp only [Function.comp_apply,nu_map,tt_map,tapeW3_map]
 · funext j k
   fin_cases k <;> simp [qval_map,tt_map,ss_map,tapeW0_map,tapeW1_map,tapeW2_map,tapeW3_map,tapeS1_map,tapeS2_map,zero_tape_map]
#print axioms b_map
#print axioms eu_map
#print axioms cof_map
end
end D6RationalStartupAST


