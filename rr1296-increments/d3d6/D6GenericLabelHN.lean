import D6GenericLabelClear
import D6CleanActualStarterHN
set_option linter.all false
namespace AtlasD6GenericLabelHN
open Polynomial Matrix AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6PhysicalLitSource AtlasD6PhysicalReplayEval
open D6FormalActualPorts D6Tag1FixedDV GammaActualKxLane GammaActualFixedNorExpr GammaActualFixedCorporate GammaActualIntegralLiterals GammaActualIntegralFixedHandoff GammaActualAllFixedNat GammaActualFixedBasis GammaActualFixedOneReplay
open AtlasD6GenericLabelBasis AtlasD6GenericLabelPacks
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable section
def labelPH (x:Tag):Nat→PE (Fin 364) A:=
 pMulE (pMulE (pMulE (pMulE (pMulE (pMulE (pMulE
 (pwrPE (litPE 1 0 0 0 3) (flag x.b0))
 (pwrPE (pAddE (litPE 1 0 0 0 6) (litPE 64 0 0 0 0)) (flag x.b2)))
 (pwrPE (pAddE (pAddE (litPE 1 0 0 0 6) (litPE 0 0 0 16 3)) (litPE (-64) 0 0 0 0)) (flag x.b3)))
 (pwrPE (pAddE (litPE 1 0 0 0 1) (litPE 2 0 0 0 0)) x.b4))
 (pwrPE (pAddE (pAddE (litPE 1 0 0 0 2) (litPE 2 0 0 0 1)) (litPE 4 0 0 0 0)) x.b5))
 (pwrPE (pQuartic false) x.b6)) (pwrPE (pQuartic true) x.b7)) (pwrPE pBlock9 x.l)
theorem labelPH_read (φ:A→+*K)(d:Fin 364→A)(x:Tag):
 readExpr φ d ∘ (labelPH x:Nat→PE (Fin 364) A)=hExpr x:=by
 simp only [labelPH,read_pMulE,read_pwrPE,read_pQuartic,read_pBlock9,read_pAddE,read_litPE,hExpr,actualHexpr,block3,integralFour,block5,block6]
 norm_num
def labelStartPE {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(d:Fin 364→A)(a:Fin 24→PT)(r:Fin w):PE (Fin 364) A:=
 .lit ⟨startCoeff B d a r,pConst 0⟩
theorem labelStartPE_read {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(a:Fin 24→PT)(r:Fin w):
 readExpr φ d (labelStartPE B d a r)=fixedStartExpr (basisData B) (fun c=>value φ d (a c)) r:=by
 simp only [labelStartPE,readExpr,PhysicalKx.read,fixedStartExpr,value_const,map_zero]
 congr 2
 funext k
 exact startCoeff_value B φ d hd a r k
def labelPackPE {w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)(d:Fin 364→A)(a:Fin 24→PT)(b k:Nat):PE (Fin 364) A:=
 sumsPE (Finset.univ.toList.map (fun r:Fin w=>if (ab r).2=b ∧ (ab r).1=k then labelStartPE B d a r else zlit))
theorem labelPackPE_read {w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(a:Fin 24→PT)(b:Nat):
 readExpr φ d ∘ labelPackPE ab B d a b=actualPackExpr ab (fixedStartExpr (basisData B) (fun c=>value φ d (a c))) b:=by
 funext k
 simp only [Function.comp_apply,labelPackPE,read_sums,actualPackExpr,List.map_map]
 congr 1
 apply List.map_congr_left
 intro r hr
 by_cases h:(ab r).2=b ∧ (ab r).1=k <;> simp [Function.comp_def,h,labelStartPE_read B φ d hd,read_zlit]
def labelNPE {w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)(d:Fin 364→A)(a:Fin 24→PT):Nat→PE (Fin 364) A:=
 pNorE pP (labelPackPE ab B d a 0) (labelPackPE ab B d a 1) (labelPackPE ab B d a 2)
theorem labelNPE_read {w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(a:Fin 24→PT):
 readExpr φ d ∘ labelNPE ab B d a=nExpr ab (basisData B) (fun c=>value φ d (a c)):=by
 simp only [labelNPE,read_pNorE,read_pP,labelPackPE_read ab B φ d hd,nExpr]
def labelH (x:Tag)(d:Fin 364→A)(u i q eu ei:PT)(k:Nat):PhysicalKx (Fin 364) A:=
 replay d u i q eu ei (labelPH x k)
def labelN {w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)(d:Fin 364→A)(u i q eu ei:PT)(a:Fin 24→PT)(k:Nat):PhysicalKx (Fin 364) A:=
 replay d u i q eu ei (labelNPE ab B d a k)
theorem labelH_read (x:Tag)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)(k:Nat):
 (labelH x d u i q eu ei k).read φ d=(hExpr x k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei):=by
 unfold labelH
 rw [read_replay φ d hd]
 have h:=congrFun (labelPH_read φ d x) k
 rw [Function.comp_apply] at h
 rw [h]
theorem labelN_read {w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)(a:Fin 24→PT)(k:Nat):
 (labelN ab B d u i q eu ei a k).read φ d=(nExpr ab (basisData B) (fun j=>value φ d (a j)) k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei):=by
 unfold labelN
 rw [read_replay φ d hd]
 have h:=congrFun (labelNPE_read ab B φ d hd a) k
 rw [Function.comp_apply] at h
 rw [h]
theorem labelH_value (x:Tag)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)
 (hU:value φ d u^3=2+value φ d q*value φ d eu)(hI:value φ d i^2= -1+value φ d q*value φ d ei)(k:Nat):
 value φ d (kxVal d u i q (labelH x d u i q eu ei k))=(prodH x (value φ d u) (value φ d i)).coeff k:=by
 rw [kxVal_read φ d hd,labelH_read x φ d hd,replay_eval _ _ _ _ _ hU hI]
 exact (eval_h_actual x (value φ d u) (value φ d i) (value φ d q)).1 k
theorem labelN_value {w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)(a:Fin 24→PT)
 (hU:value φ d u^3=2+value φ d q*value φ d eu)(hI:value φ d i^2= -1+value φ d q*value φ d ei)(k:Nat):
 value φ d (kxVal d u i q (labelN ab B d u i q eu ei a k))=(normP ab (fixedStart (value φ d u) (value φ d i) (basisData B) (fun j=>value φ d (a j)))).coeff k:=by
 rw [kxVal_read φ d hd,labelN_read ab B φ d hd,replay_eval _ _ _ _ _ hU hI]
 exact (eval_norm_actual ab (basisData B) (fun j=>value φ d (a j)) (value φ d u) (value φ d i) (value φ d q)).1 k
#print axioms labelPH_read
#print axioms labelNPE_read
#print axioms labelH_value
#print axioms labelN_value
end
end AtlasD6GenericLabelHN