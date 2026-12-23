import D6CleanErrorTapeMap
import D6CleanLiftErrorMap
namespace AtlasD6UpperBankMap
open D6PhysicalActualELiteral AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6ErrorTapeMap AtlasD6LiftErrorMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma pSub_map (f:A→+*B)(d:Fin 364→A)(x y:PA):
 portMap f (D6Tag1ActualUpperPorts.pSub d x y)=D6Tag1ActualUpperPorts.pSub (f∘d) (portMap f x) (portMap f y):=by simp [D6Tag1ActualUpperPorts.pSub,add_map,neg_map]
lemma pStep_map (f:A→+*B)(d:Fin 364→A)(D p:Nat→PA)(b n i:Nat):
 portMap f (pMonicStep d D p b n i)=pMonicStep (f∘d) (portMap f∘D) (portMap f∘p) b n i:=by
 unfold pMonicStep
 split <;> simp [pSub_map,mul_map,Function.comp_apply]
lemma pRem_map (f:A→+*B)(d:Fin 364→A)(D p:Nat→PA)(b n i:Nat):
 portMap f (pMonicRem d D b p n i)=pMonicRem (f∘d) (portMap f∘D) b (portMap f∘p) n i:=by
 induction n generalizing p with
 | zero=>rfl
 | succ n ih=>
   rw [pMonicRem,pMonicRem,ih]
   congr 1
   funext j;exact pStep_map f d D p b n j
lemma g0_map (f:A→+*B)(raw:Fin 364→A):portMap f∘g0Bank raw=g0Bank (f∘raw):=by
 funext j; unfold g0Bank
 simp only [Function.comp_apply]
 split <;> simp [bank,const_map]
lemma bankRaw_map (f:A→+*B)(raw:Fin 364→A)(s n:Nat)(hs:s+n≤364):portMap f∘bank raw s n hs=bank (f∘raw) s n hs:=by
 funext j;exact const_map f _
lemma rho_map (f:A→+*B)(raw:Fin 364→A):portMap f (rhoBank raw)=rhoBank (f∘raw):=rfl
lemma eta_map (f:A→+*B)(raw:Fin 364→A):portMap f (etaBank raw)=etaBank (f∘raw):=by simp [etaBank,portMap,ctrXi]
lemma bankTape_fn (f:A→+*B){n:Nat}(a:Fin n→PA):
 portMap f∘bankTape a=bankTape (portMap f∘a):=by funext k;exact bank_map f a k
lemma gammaG_map (f:A→+*B)(d:Fin 364→A)(D y g0 tail:Nat→PA)(rho q:PA)(n k:Nat):
 portMap f (pGammaG d D y g0 tail rho q n k)=pGammaG (f∘d) (portMap f∘D) (portMap f∘y) (portMap f∘g0) (portMap f∘tail) (portMap f rho) (portMap f q) n k := by
 unfold pGammaG
 rw [add_map,add_map,mul_map,mul_map,pRem_map]
 have h:portMap f∘(fun i=>D6Tag1ActualUpperPorts.pSub d (y i) (g0 i))=(fun i=>D6Tag1ActualUpperPorts.pSub (f∘d) ((portMap f∘y) i) ((portMap f∘g0) i)):=funext (fun i=>pSub_map f d _ _)
 rw [h];rfl
lemma gammaV_map (f:A→+*B)(d:Fin 364→A)(D p tail:Nat→PA)(q:PA)(k:Nat):
 portMap f (pGammaV0 d D p tail q k)=pGammaV0 (f∘d) (portMap f∘D) (portMap f∘p) (portMap f∘tail) (portMap f q) k := by
 unfold pGammaV0
 rw [add_map,mul_map,pSub_map,pRem_map];rfl
lemma G12_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y:Fin 9→PA):
 portMap f∘physicalG12 d raw q D Y=physicalG12 (f∘d) (f∘raw) (f q) (portMap f∘D) (portMap f∘Y):=by
 funext k
 change portMap f (tag1GTape d raw q D Y k.val)=_
 unfold tag1GTape
 rw [gammaG_map,bankTape_fn,bankTape_fn,bankTape_fn,bankTape_fn,g0_map]
 rw [show portMap f∘gTailBank raw=gTailBank (f∘raw) from bankRaw_map f raw 276 9 _]
 rw [rho_map,const_map];rfl
lemma V33_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(D:Fin 10→PA):
 portMap f∘physicalV33 d raw q D=physicalV33 (f∘d) (f∘raw) (f q) (portMap f∘D):=by
 funext k
 change portMap f (tag1VTape d raw q D k.val)=_
 unfold tag1VTape
 rw [gammaV_map,bankTape_fn,bankTape_fn,bankTape_fn]
 rw [show portMap f∘alphaBank raw=alphaBank (f∘raw) from bankRaw_map f raw 285 33 _,show portMap f∘alphaTailBank raw=alphaTailBank (f∘raw) from bankRaw_map f raw 318 9 _]
 rw [const_map];rfl
lemma W9_map (f:A→+*B)(d raw:Fin 364→A)(D:Fin 10→PA)(Y:Fin 9→PA):
 portMap f∘physicalW9 d raw D Y=physicalW9 (f∘d) (f∘raw) (portMap f∘D) (portMap f∘Y):=by
 funext k
 change portMap f (tag1WTape d raw D Y k.val)=_
 unfold tag1WTape
 rw [add_map,mul_map,pRem_map,eta_map,bankTape_fn,bank_map]
 have h:portMap f∘(fun i=>D6Tag1ActualUpperPorts.pSub d (bankTape Y i) (bankTape (g0Bank raw) i))=(fun i=>D6Tag1ActualUpperPorts.pSub (f∘d) (bankTape (portMap f∘Y) i) (bankTape (g0Bank (f∘raw)) i)):=by
   funext j;simp [Function.comp_apply,pSub_map,bank_map,g0_map]
 rw [h,show portMap f∘gTailBank raw=gTailBank (f∘raw) from bankRaw_map f raw 276 9 _]
 rfl
lemma peTag1_map (f:A→+*B)(k:Nat):portMap f (peTag1 k:PA)=peTag1 k:=by
 unfold peTag1;split_ifs <;> simp [const_map,map_ofNat]
lemma F_map (f:A→+*B)(d:Fin 364→A)(g:Fin 12→PA):
 portMap f∘fTag1Bank d g=fTag1Bank (f∘d) (portMap f∘g):=by
 have hs:portMap f∘sqBank d g=sqBank (f∘d) (portMap f∘g):=by funext j;exact mulTape_map f d g g j.val
 funext j;change portMap f (fTag1Bank d g j)=_
 unfold fTag1Bank cbBank
 rw [add_map,neg_map,mulTape_map,hs,peTag1_map]
lemma scaleRight_map (f:A→+*B){n:Nat}(a:Fin n→PA)(c:PA):portMap f∘scaleRight a c=scaleRight (portMap f∘a) (portMap f c):=by funext j;exact mul_map f _ _
lemma cubeHi_map (f:A→+*B)(d:Fin 364→A)(Y W:Fin 9→PA)(q:PA):
 portMap f∘actualCubeHi d Y W q=actualCubeHi (f∘d) (portMap f∘Y) (portMap f∘W) (portMap f q):=by
 unfold actualCubeHi
 let a : Fin 17 → PA := scaleRight (D6PhysicalActualELiteral.mt d Y Y) (pConst 3)
 let b : Fin 17 → PA := scaleRight (D6PhysicalActualELiteral.mt d Y W) (pMul (pConst 3) q)
 let c : Fin 17 → PA := scaleRight (D6PhysicalActualELiteral.mt d W W) (pMul q q)
 change portMap f ∘ D6PhysicalActualELiteral.mt d W (addT d (addT d a b) c) = _
 rw [mt_map f d W (addT d (addT d a b) c),addT_map f d (addT d a b) c,addT_map f d a b]
 dsimp only [a,b,c]
 rw [scaleRight_map f (D6PhysicalActualELiteral.mt d Y Y) (pConst 3),scaleRight_map f (D6PhysicalActualELiteral.mt d Y W) (pMul (pConst 3) q),scaleRight_map f (D6PhysicalActualELiteral.mt d W W) (pMul q q),mt_map f d Y Y,mt_map f d Y W,mt_map f d W W]
 simp only [mul_map,const_map,map_ofNat]
theorem actualEf_map (f:A→+*B)(d:Fin 364→A)(D:Fin 10→PA)(Y W E:Fin 9→PA)(q:PA):
 portMap f∘actualEfBank d D Y W E q=actualEfBank (f∘d) (portMap f∘D) (portMap f∘Y) (portMap f∘W) (portMap f∘E) (portMap f q):=by
 funext k;change portMap f (actualEfBank d D Y W E q k)=_
 unfold actualEfBank
 rw [pRem_map,bankTape_fn,bankTape_fn,addT_map,cubeHi_map]
#print axioms G12_map
#print axioms V33_map
#print axioms W9_map
#print axioms F_map
#print axioms actualEf_map
end AtlasD6UpperBankMap