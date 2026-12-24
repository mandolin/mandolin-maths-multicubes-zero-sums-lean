import D6SourceCoefficientStartupNormAST
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart AtlasD6PolyQ AtlasD6StartMap AtlasD6RingMap AtlasD6DnormMap AtlasD6PolyNu AtlasD6PolyW AtlasD6PolyTape AtlasD6ActualSpectrumPair AtlasCofSpectral AtlasD6PhysicalRead AtlasD6PhysicalAux AtlasD6PhysicalProduction AtlasD6Aux
open AtlasRaw137 AtlasSixBridge D6Tag1DnormActual D6ActualJbase GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def blockAST (f:P→+*B)(j:Fin 4):Block B:=
 ⟨f (vars (blockIdx j 0)),f (vars (blockIdx j 1)),f (vars (blockIdx j 2)),f (vars (blockIdx j 3)),f (vars (blockIdx j 4)),f (vars (blockIdx j 5)),f (vars (blockIdx j 6))⟩
def fAST (f:P→+*B)(j:Fin 4):Fact B:=valFactor (rAST f) (factorK j) (blockAST f j)
theorem F_map (f:P→+*B)(j:Fin 4):mapFact f (pF j)=fAST f j:=by
 unfold pF pBlock fAST blockAST valFactor mapFact vBlock
 simp [r_map,map_ofNat,map_intCast]
def extraAST (f:P→+*B)(sh:Fin 4→Nat)(n:Fin 81):B:=
 ∑ i:Fin (n.val+1), ((-1:B)^i.val*∏ j:Fin 4,momAt (rAST f) (fAST f j) (i.val+sh j))*eAST f ⟨n.val-i.val,by omega⟩
theorem extra_map_AST (f:P→+*B)(sh:Fin 4→Nat):f∘pExtra sh=extraAST f sh:=by
 funext n
 unfold pExtra extraAST
 simp only [Function.comp_apply,map_sum,map_mul,map_pow,map_neg,map_one,map_prod,actual_momAt_map,F_map,r_map]
 apply Finset.sum_congr rfl
 intro i _
 rw [show f (pE vars pR ⟨n.val-i.val,by omega⟩)=eAST f ⟨n.val-i.val,by omega⟩ from congrFun (e_map f) ⟨n.val-i.val,by omega⟩]
def w0AST (f:P→+*B):Fin 81→B:=extraAST f (shAt 0 0)
def w1AST (f:P→+*B)(j:Fin 4):Fin 81→B:=extraAST f (shAt j 1)
def w2AST (f:P→+*B)(j:Fin 4):Fin 81→B:=extraAST f (shAt j 2)
def w3AST (f:P→+*B)(j:Fin 4):Fin 81→B:=extraAST f (shAt j 3)
theorem w0_map (f:P→+*B):f∘pW0=w0AST f:=extra_map_AST f _
theorem w1_map (f:P→+*B)(j:Fin 4):f∘pW1 j=w1AST f j:=extra_map_AST f _
theorem w2_map (f:P→+*B)(j:Fin 4):f∘pW2 j=w2AST f j:=extra_map_AST f _
theorem w3_map (f:P→+*B)(j:Fin 4):f∘pW3 j=w3AST f j:=extra_map_AST f _
def s1AST (f:P→+*B)(j:Fin 4)(i:Fin 80):B:=sremReg (w1AST f j) (w1AST f j) (w0AST f) (w2AST f j) (eAST f) i.val
def s2AST (f:P→+*B)(j:Fin 4)(i:Fin 80):B:=sremReg (w1AST f j) (w2AST f j) (w0AST f) (w3AST f j) (eAST f) i.val
theorem s1_map (f:P→+*B)(j:Fin 4):f∘pS1 j=s1AST f j:=by
 funext i
 simp only [Function.comp_apply,pS1,sremMap,w1_map,w0_map,w2_map,e_map,s1AST]
theorem s2_map (f:P→+*B)(j:Fin 4):f∘pS2 j=s2AST f j:=by
 funext i
 simp only [Function.comp_apply,pS2,sremMap,w1_map,w0_map,w2_map,w3_map,e_map,s2AST]
def weightedAST (f:P→+*B)(n:Nat)(co:Fin (n+1)→B)(m:Fin 16):Fin 6→B:=
 ∑ i:Fin (n+1),(co i*cAST f^(n-i.val)) • AtlasXorPower.powerTape AtlasSix.mul (dsAST f) (kAST f) i.val m
theorem weighted_map (f:P→+*B)(n:Nat)(co:Fin (n+1)→P)(m:Fin 16):
 vecMap f (pWeighted n co m)=weightedAST f n (f∘co) m:=by
 funext k
 unfold pWeighted weightedAST vecMap
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,map_pow,Function.comp_apply,c_map]
 apply Finset.sum_congr rfl
 intro i _
 have h:=powerTape_map f pDs pK i.val
 rw [ds_map,k_map] at h
 congr 1
 exact congrFun (congrFun h m) k
def tapeAST (f:P→+*B)(n:Nat)(co:Fin (n+1)→B)(i:Fin 16):WorkSix B:=enc (weightedAST f n co i)
theorem tape_map (f:P→+*B)(n:Nat)(co:Fin (n+1)→P):
 workMap f∘pTape n co=tapeAST f n (f∘co):=by
 funext i
 simp only [Function.comp_apply,pTape,work_enc,weighted_map,tapeAST]
def tapeW0AST (f:P→+*B):Fin 16→WorkSix B:=tapeAST f 80 (w0AST f)
def tapeW1AST (f:P→+*B)(j:Fin 4):Fin 16→WorkSix B:=tapeAST f 80 (w1AST f j)
def tapeW2AST (f:P→+*B)(j:Fin 4):Fin 16→WorkSix B:=tapeAST f 80 (w2AST f j)
def tapeW3AST (f:P→+*B)(j:Fin 4):Fin 16→WorkSix B:=tapeAST f 80 (w3AST f j)
def tapeS1AST (f:P→+*B)(j:Fin 4):Fin 16→WorkSix B:=tapeAST f 79 (s1AST f j)
def tapeS2AST (f:P→+*B)(j:Fin 4):Fin 16→WorkSix B:=tapeAST f 79 (s2AST f j)
theorem tapeW0_map (f:P→+*B):workMap f∘tapeW0=tapeW0AST f:=by rw [tapeW0,tape_map,w0_map];rfl
theorem tapeW1_map (f:P→+*B)(j:Fin 4):workMap f∘tapeW1 j=tapeW1AST f j:=by rw [tapeW1,tape_map,w1_map];rfl
theorem tapeW2_map (f:P→+*B)(j:Fin 4):workMap f∘tapeW2 j=tapeW2AST f j:=by rw [tapeW2,tape_map,w2_map];rfl
theorem tapeW3_map (f:P→+*B)(j:Fin 4):workMap f∘tapeW3 j=tapeW3AST f j:=by rw [tapeW3,tape_map,w3_map];rfl
theorem tapeS1_map (f:P→+*B)(j:Fin 4):workMap f∘tapeS1 j=tapeS1AST f j:=by rw [tapeS1,tape_map,s1_map];rfl
theorem tapeS2_map (f:P→+*B)(j:Fin 4):workMap f∘tapeS2 j=tapeS2AST f j:=by rw [tapeS2,tape_map,s2_map];rfl
#print axioms F_map
#print axioms tapeW0_map
#print axioms tapeS2_map
end
end D6RationalStartupAST

