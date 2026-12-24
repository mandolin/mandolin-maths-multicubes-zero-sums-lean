import D6CleanFourCoeffMap
namespace AtlasD6KxMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6BasisMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1FixedDV
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
local notation "KA" => PhysicalKx (Fin 364) A
def kxMap (f:A→+*B)(x:KA):PhysicalKx (Fin 364) B := ⟨portMap f∘x.c,portMap f x.e⟩
lemma sourcePow_map (f:A→+*B)(x:PA)(n:Nat):portMap f (sourcePow x n)=sourcePow (portMap f x) n:=by
 unfold sourcePow
 exact pow_map f _ _
lemma kcub_map (f:A→+*B)(d:Fin 364→A)(a b:Fin 3→PA)(k:Fin 3):
 portMap f (kcub d a b k)=kcub (f∘d) (portMap f∘a) (portMap f∘b) k := by
 fin_cases k <;> simp [kcub,add_map,mul_map,const_map,Function.comp_apply,map_ofNat]
lemma lowmul_map (f:A→+*B)(d:Fin 364→A)(a b:Fin 6→PA)(k:Fin 6):
 portMap f (kxLowMul d a b k)=kxLowMul (f∘d) (portMap f∘a) (portMap f∘b) k := by
 unfold kxLowMul
 split <;> simp only [pSub,add_map,neg_map,kcub_map,Function.comp_apply] <;> rfl
lemma kxlow_map (f:A→+*B)(d:Fin 364→A)(u i:PA)(a:KA):
 portMap f (kxLow d u i a)=kxLow (f∘d) (portMap f u) (portMap f i) (kxMap f a) := by
 unfold kxLow sourceDot
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext j
 rw [Function.comp_apply,mul_map]
 congr 1
 fin_cases j
 · exact (const_map f (1:A)).trans (congrArg pConst (map_one f))
 · rfl
 · exact mul_map f u u
 · rfl
 · exact mul_map f i u
 · change portMap f (pMul (pMul i u) u)=_;rw [mul_map,mul_map];rfl
lemma kxval_map (f:A→+*B)(d:Fin 364→A)(u i q:PA)(a:KA):
 portMap f (kxVal d u i q a)=kxVal (f∘d) (portMap f u) (portMap f i) (portMap f q) (kxMap f a) := by
 unfold kxVal
 rw [add_map,mul_map,kxlow_map]
 rfl
lemma errorcell_map (f:A→+*B)(d:Fin 364→A)(u i eu ei:PA)(U J:Nat):
 portMap f (kxErrorCell d u i eu ei U J)=kxErrorCell (f∘d) (portMap f u) (portMap f i) (portMap f eu) (portMap f ei) U J := by
 by_cases hU:U≥3 <;> by_cases hJ:J≥2 <;>
 simp [kxErrorCell,hU,hJ,add_map,mul_map,const_map,sourcePow_map,map_ofNat]
lemma errprod_map (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(x y:KA):
 portMap f (kxErrorProduct d u i q eu ei x y)=kxErrorProduct (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) (kxMap f x) (kxMap f y) := by
 unfold kxErrorProduct kxErrorList
 rw [fold_map,add_map,mul_map,mul_map,kxval_map,kxlow_map]
 congr 1
 simp [List.map_flatten,List.map_ofFn,Function.comp_def,apply_ite,mul_map,const_map,errorcell_map,kxMap]
theorem kxmul_map (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(x y:KA):
 kxMap f (kxMul d u i q eu ei x y)=kxMul (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) (kxMap f x) (kxMap f y) := by
 unfold kxMul kxMap
 congr 1
 · funext j; exact lowmul_map f d x.c y.c j
 · exact errprod_map f d u i q eu ei x y
lemma kxsub_map (f:A→+*B)(d:Fin 364→A)(x y:KA):
 kxMap f (kxSub d x y)=kxSub (f∘d) (kxMap f x) (kxMap f y) := by
 unfold kxSub kxMap
 congr 1
 · funext j; simp [pSub,Function.comp_apply,add_map,neg_map]
 · simp [pSub,add_map,neg_map]
#print axioms kxmul_map
#print axioms kxsub_map
end AtlasD6KxMap