import D6CleanPEMap
namespace AtlasD6LiftMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6KxMap AtlasD6PEMap AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6PhysicalLitSource AtlasD6ActualNExpr AtlasD6ActualStarterHN AtlasD6ActualStartupLift D6Tag1FixedDV D6FormalActualPorts
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
local notation "EX" => PE (Fin 364) A
local notation "EB" => PE (Fin 364) B
local notation "KA" => PhysicalKx (Fin 364) A
lemma pAddE_map (f:A→+*B)(a b:Nat→EX):peMap f∘pAddE a b=pAddE (peMap f∘a) (peMap f∘b):=rfl
lemma pwr_map (f:A→+*B)(a:Nat→EX)(n:Nat):
 peMap f∘pwrPE a n=pwrPE (peMap f∘a) n := by
 induction n with
 | zero=>exact litPE_map f 1 0 0 0 0
 | succ n ih=>rw [pwrPE,pwrPE,pMulE_map,ih]
lemma quartic_map (f:A→+*B)(r:Bool):peMap f∘(pQuartic r:Nat→EX)=(pQuartic r:Nat→EB):=by
 simp only [pQuartic,pAddE_map,litPE_map]
lemma block9_map (f:A→+*B):peMap f∘(pBlock9:Nat→EX)=(pBlock9:Nat→EB):=by
 simp only [pBlock9,pAddE_map,litPE_map]
lemma pH_map (f:A→+*B):peMap f∘(pH:Nat→EX)=(pH:Nat→EB):=by
 simp only [pH,pMulE_map,pwr_map,litPE_map,quartic_map,block9_map]
lemma Hmap (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA):
 kxMap f∘H d u i q eu ei=H (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) := by
 funext j
 change kxMap f (replay d u i q eu ei (pH j))=_
 rw [replay_map]
 exact congrArg (replay (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei)) (congrFun (pH_map f) j)
lemma Nmap (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(a:Fin 24→PA):
 kxMap f∘N d u i q eu ei a=N (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) (portMap f∘a) := by
 funext j
 simp only [Function.comp_apply,N,replay_map]
 by_cases h:j<34
 · simp only [h,if_true]
   exact congrArg (replay (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei)) (congrFun (nPE_map f d a) j)
 · simp only [h,if_false,zlit_map]
lemma row_map (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(D a:Nat→KA)(n m k:Nat):
 kxMap f (row (kxSub d) (fun x y=>kxMul d u i q eu ei y x) D n m a k)=row (kxSub (f∘d)) (fun x y=>kxMul (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) y x) (kxMap f∘D) n m (kxMap f∘a) k := by
 unfold row
 split <;> simp [kxsub_map,kxmul_map,Function.comp_apply]
lemma dv_map' (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(D a:Nat→KA)(n m:Nat):
 kxMap f∘sourceDV (kxSub d) (kxMul d u i q eu ei) D n a m=
 sourceDV (kxSub (f∘d)) (kxMul (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei)) (kxMap f∘D) n (kxMap f∘a) m := by
 induction m generalizing a with
 | zero=>rfl
 | succ m ih=>
   unfold sourceDV at *
   rw [dv,dv,ih]
   congr 1
   funext j;exact row_map f d u i q eu ei D a n m j
theorem lift_Gmap (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(a:Fin 24→PA):
 portMap f∘(lift d u i q eu ei a).1=(lift (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) (portMap f∘a)).1 := by
 funext j
 unfold lift fixedStartupLift
 rw [Function.comp_apply,kxval_map]
 have hv:=dv_map' f d u i q eu ei (H d u i q eu ei) (N d u i q eu ei a) 6 28
 rw [Hmap,Nmap] at hv
 exact congrArg (kxVal (f∘d) (portMap f u) (portMap f i) (portMap f q)) (congrFun hv (6+j.val))
#print axioms lift_Gmap
end AtlasD6LiftMap