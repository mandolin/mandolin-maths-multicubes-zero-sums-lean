import D6CleanKxMap
namespace AtlasD6PEMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6BasisMap AtlasD6KxMap AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6PhysicalLitSource AtlasD6ActualNExpr D6Tag1FixedDV D6FormalActualPorts
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
local notation "EX" => PE (Fin 364) A
local notation "EB" => PE (Fin 364) B
def peMap (f:A→+*B):EX→EB
 | .lit x=>.lit (kxMap f x)
 | .plus x y=>.plus (peMap f x) (peMap f y)
 | .neg x=>.neg (peMap f x)
 | .times x y=>.times (peMap f x) (peMap f y)
lemma replay_map (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(x:EX):
 kxMap f (replay d u i q eu ei x)=replay (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) (peMap f x) := by
 induction x with
 | lit x=>rfl
 | plus x y hx hy=>
   simp only [replay,peMap]
   rw [←hx,←hy];unfold AtlasD6PhysicalExpr.add kxMap
   congr 1
   · funext j;exact add_map f d _ _
   · exact add_map f d _ _
 | neg x hx=>
   simp only [replay,peMap]
   rw [←hx];unfold AtlasD6PhysicalExpr.neg kxMap
   congr 1
   · funext j;exact neg_map f _
   · exact neg_map f _
 | times x y hx hy=>simp only [replay,peMap,kxmul_map,hx,hy]
lemma zlit_map (f:A→+*B):peMap f (zlit:EX)=(zlit:EB) := by
 unfold zlit peMap kxMap
 congr 1
 congr 1
 · funext j;simp [Function.comp_apply,const_map]
 · simp [const_map]
lemma intLit_map (f:A→+*B)(c:ℤ):peMap f (intLit c:EX)=(intLit c:EB) := by
 unfold intLit peMap kxMap
 congr 1
 congr 1
 · funext j;by_cases h:j=0 <;> simp [h,Function.comp_apply,const_map]
 · simp [const_map]
lemma sums_map (f:A→+*B)(x:List EX):peMap f (sumsPE x)=sumsPE (x.map (peMap f)) := by
 induction x with
 | nil=>exact zlit_map f
 | cons x xs hx=>simp only [sumsPE,peMap,List.map_cons,hx]
lemma pMulE_map (f:A→+*B)(x y:Nat→EX):
 peMap f∘pMulE x y=pMulE (peMap f∘x) (peMap f∘y):=by
 funext j;simp [pMulE,sums_map,List.map_map,Function.comp_def,peMap]
lemma pNorE_map (f:A→+*B)(P a b c:Nat→EX):
 peMap f∘pNorE P a b c=pNorE (peMap f∘P) (peMap f∘a) (peMap f∘b) (peMap f∘c):=by
 have hp:∀x y:Nat→EX,peMap f∘pAddE x y=pAddE (peMap f∘x) (peMap f∘y):=fun _ _=>rfl
 have hs:∀x y:Nat→EX,peMap f∘pSubE x y=pSubE (peMap f∘x) (peMap f∘y):=fun _ _=>rfl
 have h3:∀x:Nat→EX,peMap f∘pScale3E x=pScale3E (peMap f∘x):=by intro x;funext j;simp [pScale3E,Function.comp_apply,peMap,intLit_map]
 simp only [pNorE,pCubeE,hp,hs,h3,pMulE_map]
lemma kxPE_map (f:A→+*B)(a b c e:ℤ):peMap f (kxPE a b c e:EX)=(kxPE a b c e:EB):=by
 unfold kxPE peMap kxMap
 congr 1
 congr 1
 · funext j; simp only [Function.comp_apply,const_map];split_ifs <;> simp
 · simp [const_map]
lemma litPE_map (f:A→+*B)(a b c e:ℤ)(n:Nat):
 peMap f∘(litPE a b c e n:Nat→EX)=(litPE a b c e n:Nat→EB):=by
 funext j;by_cases h:j=n <;> simp [litPE,h,Function.comp_apply,kxPE_map,zlit_map]
lemma pP_map (f:A→+*B):peMap f∘(pP:Nat→EX)=(pP:Nat→EB):=by
 unfold pP
 change pAddE (peMap f∘litPE 128 0 0 0 6) (peMap f∘litPE (-8192) 0 0 0 0)=_
 rw [litPE_map,litPE_map]
lemma pack_map (f:A→+*B)(d:Fin 364→A)(a:Fin 24→PA)(b:Nat):
 peMap f∘packPE d a b=packPE (f∘d) (portMap f∘a) b:=by
 funext k
 simp only [Function.comp_apply,packPE,sums_map,List.map_map]
 congr 1
 apply List.map_congr_left
 intro r hr
 by_cases h:(D6Tag1G8.ab r).2=b ∧ (D6Tag1G8.ab r).1=k
 · simp [h,startPE,peMap,kxMap,const_map];funext j;exact startCoeff_map f d a r j
 · simp [h,zlit_map]
theorem nPE_map (f:A→+*B)(d:Fin 364→A)(a:Fin 24→PA):
 peMap f∘nPE d a=nPE (f∘d) (portMap f∘a) := by
 simp only [nPE,pNorE_map,pP_map,pack_map]
#print axioms replay_map
#print axioms nPE_map
end AtlasD6PEMap