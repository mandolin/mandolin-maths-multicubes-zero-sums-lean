import D6CleanLateYMap
namespace AtlasD6ErrorTapeMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6G4Map AtlasD6LateDMap AtlasD6LateYMap D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6PhysicalComp36 D6ActualMovingTwo D6PhysicalQuotient
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma mt_map (f:A→+*B)(d:Fin 364→A){n m:Nat}(a:Fin n→PA)(b:Fin m→PA):
 portMap f∘mt d a b=mt (f∘d) (portMap f∘a) (portMap f∘b):=by
 funext k;exact mulTape_map f d a b k.val
lemma addT_map (f:A→+*B)(d:Fin 364→A){n m:Nat}(a:Fin n→PA)(b:Fin m→PA):
 portMap f∘addT d a b=addT (f∘d) (portMap f∘a) (portMap f∘b):=by
 funext k
 simp only [Function.comp_apply,addT,add_map,padded_map,List.map_ofFn]
lemma negT_map (f:A→+*B){n:Nat}(a:Fin n→PA):portMap f∘negT a=negT (portMap f∘a):=by
 funext j;exact neg_map f _
lemma sc_map (f:A→+*B){n:Nat}(v:PA)(a:Fin n→PA):portMap f∘sc v a=sc (portMap f v) (portMap f∘a):=by
 funext j;exact mul_map f _ _
lemma cubeT_map (f:A→+*B)(d:Fin 364→A){n:Nat}(a:Fin n→PA):
 portMap f∘cubeT d a=cubeT (f∘d) (portMap f∘a):=by
 simp only [cubeT,mt_map]
lemma cube9_map (f:A→+*B)(d:Fin 364→A)(a:Fin 9→PA):
 portMap f∘cube9 d a=cube9 (f∘d) (portMap f∘a):=by unfold cube9; rw [mt_map,mt_map]
lemma num9_map (f:A→+*B)(d:Fin 364→A)(a:Fin 9→PA)(P:Fin 7→PA):
 portMap f∘num9 d a P=num9 (f∘d) (portMap f∘a) (portMap f∘P):=by
 unfold num9
 calc
  _ = addT (f∘d) (portMap f∘cube9 d a) (portMap f∘negT P) := addT_map f d (cube9 d a) (negT P)
  _ = _ := congrArg₂ (addT (f∘d)) (cube9_map f d a) (negT_map f P)
lemma scalarErr_map (f:A→+*B)(d:Fin 364→A)(x y q:PA):
 portMap f (sourceScalarCubeErr d x y q)=sourceScalarCubeErr (f∘d) (portMap f x) (portMap f y) (portMap f q) := by
 simp only [sourceScalarCubeErr,add_map,mul_map,const_map,map_ofNat]
lemma cubeErr_map (f:A→+*B)(d:Fin 364→A)(q:A)(z v:Fin 9→PA):
 portMap f∘cubeErr9 d q z v=cubeErr9 (f∘d) (f q) (portMap f∘z) (portMap f∘v):=by
 unfold cubeErr9
 let a := sc (pConst 3) (mt d z z)
 let b := sc (pMul (pConst 3) (pConst q)) (mt d z v)
 let c := sc (pMul (pConst q) (pConst q)) (mt d v v)
 change portMap f ∘ mt d v (addT d (addT d a b) c) = _
 rw [mt_map f d v (addT d (addT d a b) c),addT_map f d (addT d a b) c,addT_map f d a b]
 dsimp only [a,b,c]
 rw [sc_map f (pConst 3) (mt d z z),sc_map f (pMul (pConst 3) (pConst q)) (mt d z v),sc_map f (pMul (pConst q) (pConst q)) (mt d v v),mt_map f d z z,mt_map f d z v,mt_map f d v v]
 simp only [const_map,mul_map,map_ofNat]
lemma remFn_map (f:A→+*B)(d:Fin 364→A)(n:Nat)(D:Nat→PA){m:Nat}(a:Fin m→PA):
 portMap f∘initialRemainder d n D (List.ofFn a)=initialRemainder (f∘d) n (portMap f∘D) (List.ofFn (portMap f∘a)):=by
 funext j;rw [Function.comp_apply,initial_map,List.map_ofFn]
lemma quotFn_map (f:A→+*B)(d:Fin 364→A){n m:Nat}(D:Nat→PA)(a:Fin m→PA):
 portMap f∘quotTape d (n:=n) D a=quotTape (f∘d) (n:=n) (portMap f∘D) (portMap f∘a):=by
 funext j;exact quot_map f d D a j
lemma rawDXL_map (f:A→+*B)(d:Fin 364→A)(e:PA)(D:Fin 10→PA):
 portMap f∘rawDXL d e D=rawDXL (f∘d) (portMap f e) (portMap f∘D):=by
 funext k;exact congrFun (cp_map f d e 9 D) _
lemma E0_map (f:A→+*B)(d:Fin 364→A)(D:Nat→PA){l m:Nat}(H:Fin l→PA)(G zeta:Fin 10→PA)(err:Fin m→PA)(t ell:PA):
 portMap f∘E0Tape d D H G zeta err t ell=E0Tape (f∘d) (portMap f∘D) (portMap f∘H) (portMap f∘G) (portMap f∘zeta) (portMap f∘err) (portMap f t) (portMap f ell):=by
 simp only [E0Tape,remFn_map,addT_map,negT_map,mt_map,sc_map]
lemma EZ_map (f:A→+*B)(d:Fin 364→A)(q:A)(D:Nat→PA)(b:Fin 10→PA)(c:Fin 8→PA)(E0 Z0 de inv:Fin 9→PA)(ei:PA):
 portMap f∘EZTape d q D b c E0 Z0 de inv ei=EZTape (f∘d) (f q) (portMap f∘D) (portMap f∘b) (portMap f∘c) (portMap f∘E0) (portMap f∘Z0) (portMap f∘de) (portMap f∘inv) (portMap f ei):=by
 simp only [EZTape,remFn_map,addT_map,mt_map,cubeT_map,negT_map,pole_map,sc_map,scalarErr_map,const_map,map_one,cubeErr_map]
lemma Ef_map (f:A→+*B)(d:Fin 364→A)(q:A)(D0 Df:Nat→PA)(D:Fin 10→PA)(Z E:Fin 9→PA)(eps h j18 j5:PA)(Pe:Fin 7→PA):
 portMap f∘EfTape d q D0 Df D Z E eps h j18 j5 Pe=EfTape (f∘d) (f q) (portMap f∘D0) (portMap f∘Df) (portMap f∘D) (portMap f∘Z) (portMap f∘E) (portMap f eps) (portMap f h) (portMap f j18) (portMap f j5) (portMap f∘Pe):=by
 simp only [EfTape,remFn_map,addT_map,negT_map,sc_map,pow_map,mul_map,const_map,map_ofNat,map_one,scalarErr_map,mt_map,cp_map,rawDXL_map]
 rw [quotFn_map,num9_map,pole_map]
lemma Efinal_map (f:A→+*B)(d:Fin 364→A)(q:A)(Df DD:Nat→PA)(Zf Ef dx dy:Fin 9→PA)(Pe:Fin 7→PA):
 portMap f∘EfinalTape d q Df DD Zf Ef dx dy Pe=EfinalTape (f∘d) (f q) (portMap f∘Df) (portMap f∘DD) (portMap f∘Zf) (portMap f∘Ef) (portMap f∘dx) (portMap f∘dy) (portMap f∘Pe):=by
 simp only [EfinalTape,remFn_map,addT_map,cubeErr_map,negT_map,mt_map,quotFn_map,num9_map]
#print axioms E0_map
#print axioms EZ_map
#print axioms Ef_map
#print axioms Efinal_map
end AtlasD6ErrorTapeMap