import D6SourceCoefficientStartupTapeAST
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart AtlasD6PolyQ AtlasD6StartMap AtlasD6RingMap AtlasD6DnormMap AtlasD6PolyNu AtlasD6PolyW AtlasD6PolyTape AtlasD6PolyJ AtlasD6JMap AtlasD6RelativeMap AtlasJbaseFinal AtlasD6PhysicalPairLaw AtlasD6ActualSpectrumPair AtlasCofSpectral
open AtlasRaw137 AtlasSixBridge D6Tag1DnormActual D6ActualJbase
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def dWorkAST (f:P→+*B):Nat→WorkSix B:=fun i=>scalar (deltaAST f i)
def upAST (f:P→+*B):Fin 16→WorkSix B:=fun i=>enc (uAST f i)
def nvecAST (f:P→+*B):Fin 6→B:=decode (normAST f).1
def relAST (f:P→+*B):Fin 16→WorkSix B:=actualL (dWorkAST f) 4 (upAST f)
def ccAST (f:P→+*B):Fin 16→WorkSix B:=enc (AtlasSix.barOf (nvecAST f)) • relAST f
theorem dwork_map (f:P→+*B):workMap f∘pD=dWorkAST f:=by
 funext i
 simp only [Function.comp_apply,pD,work_scalar,dWorkAST]
 rw [show f (pDelta i)=deltaAST f i from congrFun (delta_map f) i]
theorem up_map (f:P→+*B):workMap f∘pUP=upAST f:=by
 funext i
 simp only [Function.comp_apply,pUP,work_enc,upAST]
 exact congrArg enc (congrFun (u_map f) i)
theorem nvec_map (f:P→+*B):vecMap f pNorm=nvecAST f:=by
 unfold pNorm nvecAST
 rw [←work_decode]
 exact congrArg decode (congrArg Prod.fst (norm_map f))
theorem rel_map (f:P→+*B):workMap f∘pRel=relAST f:=by
 unfold pRel relAST
 rw [L_map,dwork_map,up_map]
theorem cc_map (f:P→+*B):workMap f∘pCC=ccAST f:=by
 unfold pCC ccAST
 rw [AtlasD6RelativeMap.smul_map,work_enc,bar_map,nvec_map,rel_map]
def nuAST (f:P→+*B)(X:Fin 16→WorkSix B):B:=∑ i:Fin 16,dsAST f i.val*decode (ccAST f i*X i) 0
theorem nu_map (f:P→+*B)(X:Fin 16→WP):f (pNu X)=nuAST f (workMap f∘X):=by
 unfold pNu nuAST
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw [map_mul,show f (pDs i.val)=dsAST f i.val from congrFun (ds_map f) i.val]
 rw [show f (decode (pCC i*X i) 0)=decode (workMap f (pCC i*X i)) 0 from (congrFun (work_decode _ _) 0).symm,map_mul]
 rw [show workMap f (pCC i)=ccAST f i from congrFun (cc_map f) i]
 rfl
def jAST (f:P→+*B)(X Y Z V E:Fin 16→WorkSix B):B:=
 let J:=jIter (dWorkAST f) 4 ⟨upAST f,E,X,Y,Z,V⟩
 finalRaw (decode (J.U 0)) (decode (J.E 0)) (decode (J.X 0)) (decode (J.Y 0)) (decode (J.Z 0)) (decode (J.W 0))
def qvalAST (f:P→+*B)(X Y Z V E:Fin 16→WorkSix B):B:=rAST f*jAST f X Y Z V E
theorem j_map (f:P→+*B)(X Y Z V E:Fin 16→WP):
 f (pJ X Y Z V E)=jAST f (workMap f∘X) (workMap f∘Y) (workMap f∘Z) (workMap f∘V) (workMap f∘E):=by
 let wf:=workMap f
 let J:=jIter pD 4 ⟨pUP,E,X,Y,Z,V⟩
 have hJ:stateMap wf J=jIter (dWorkAST f) 4 ⟨upAST f,wf∘E,wf∘X,wf∘Y,wf∘Z,wf∘V⟩:=by
   unfold J
   rw [iter_map,dwork_map]
   simp only [stateMap]
   rw [show wf∘pUP=upAST f from up_map f]
 have h (x:WP):f∘decode x=decode (wf x):=(work_decode f x).symm
 unfold pJ jAST
 dsimp only
 rw [final_map]
 change finalRaw (f∘decode (J.U 0)) (f∘decode (J.E 0)) (f∘decode (J.X 0)) (f∘decode (J.Y 0)) (f∘decode (J.Z 0)) (f∘decode (J.W 0))=_
 simp only [h]
 change finalRaw (decode ((stateMap wf J).U 0)) (decode ((stateMap wf J).E 0)) (decode ((stateMap wf J).X 0)) (decode ((stateMap wf J).Y 0)) (decode ((stateMap wf J).Z 0)) (decode ((stateMap wf J).W 0))=_
 rw [hJ]
theorem qval_map (f:P→+*B)(X Y Z V E:Fin 16→WP):
 f (pQval X Y Z V E)=qvalAST f (workMap f∘X) (workMap f∘Y) (workMap f∘Z) (workMap f∘V) (workMap f∘E):=by
 rw [pQval,map_mul,r_map,j_map]
 rfl
#print axioms nu_map
#print axioms j_map
#print axioms qval_map
end
end D6RationalStartupAST

