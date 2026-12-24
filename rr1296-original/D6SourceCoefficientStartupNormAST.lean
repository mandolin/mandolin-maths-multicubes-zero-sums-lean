import D6SourceCoefficientStartupCoreAST
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart AtlasD6PolyQ AtlasD6StartMap AtlasD6RingMap AtlasD6DnormMap
open AtlasRaw137 AtlasSixBridge D6Tag1DnormActual D6ActualJbase
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def zAST (f:P→+*B):Fin 6→B:=AtlasSix.mkZ (aAST f) (tauAST f) (eAST f 1)
def cAST (f:P→+*B):B:=AtlasSix.mkC (xAST f) (phiAST f) (zAST f) (ellAST f)
def gammaAST (f:P→+*B):B:=AtlasSix.gammaOf (xAST f) (phiAST f)
def kAST (f:P→+*B):Fin 16→Fin 6→B:=gammaAST f • aAST f
def powersAST (f:P→+*B)(j:Fin 82):Fin 16→Fin 6→B:=
 AtlasXorPower.powerTape AtlasSix.mul (dsAST f) (kAST f) j.val
def uAST (f:P→+*B):Fin 16→Fin 6→B:=AtlasStartupEval.ev (eAST f) (cAST f) (powersAST f)
def utAST (f:P→+*B):Fin 16→Fin 6→B:=AtlasStartupEval.ev (epAST f) (cAST f) (powersAST f)
def h0AST (f:P→+*B):Fin 6→B:=AtlasSix.mkH0 (xAST f) (phiAST f) (zAST f) (ellAST f) (cAST f) (utAST f) (tauAST f)
theorem z_map (f:P→+*B):vecMap f pZ=zAST f:=by
 rw [pZ,mkZ_map,tau_map]
 rw [show (fun i=>vecMap f (pA i))=aAST f from a_map f]
 rw [show f (pE vars pR 1)=eAST f 1 from congrFun (e_map f) 1]
 rfl
theorem c_map (f:P→+*B):f pC=cAST f:=by rw [pC,mkC_map,x_map,phi_map,z_map,ell_map];rfl
theorem gamma_map_AST (f:P→+*B):f pGamma=gammaAST f:=by rw [pGamma,gamma_map,x_map,phi_map];rfl
theorem k_map (f:P→+*B):tapeMap f pK=kAST f:=by
 funext j
 change vecMap f (pGamma • pA j)=_
 rw [smul_map,gamma_map_AST]
 rw [show vecMap f (pA j)=aAST f j from congrFun (a_map f) j]
 rfl
theorem powers_map (f:P→+*B)(j:Fin 82):tapeMap f (pPowers j)=powersAST f j:=by
 rw [pPowers,powerTape_map,ds_map,k_map]
 rfl
theorem u_map (f:P→+*B):tapeMap f pU=uAST f:=by
 rw [pU,AtlasD6StartMap.eval_map,c_map,e_map]
 simp_rw [powers_map]
 rfl
theorem ut_map (f:P→+*B):tapeMap f pUt=utAST f:=by
 rw [pUt,AtlasD6StartMap.eval_map,c_map,ep_map]
 simp_rw [powers_map]
 rfl
theorem h0_map (f:P→+*B):vecMap f pH0=h0AST f:=by
 rw [pH0,H0_map,x_map,phi_map,z_map,ell_map,c_map,tau_map]
 rw [show (fun i=>vecMap f (pUt i))=utAST f from ut_map f]
 rfl
def normAST (f:P→+*B):WorkSix B×WorkSix B:=
 actualDnormNO (fun i=>scalar (tAST f i)) (fun i=>scalar (deltaAST f i)) (fun i=>scalar (nAST f i))
 (enc (AtlasSix.barOf (xAST f))) 4 (fun i=>enc (uAST f i)) (enc (h0AST f))
theorem norm_map (f:P→+*B):Prod.map (workMap f) (workMap f) pNO=normAST f:=by
 unfold pNO normAST
 rw [actualNO_map]
 have ht:workMap f∘(fun i=>scalar (pT i))=(fun i=>scalar (tAST f i)):=by
   funext i;simp only [Function.comp_apply,work_scalar]
   rw [show f (pT i)=tAST f i from congrFun (t_map f) i]
 have hn:workMap f∘(fun i=>scalar (pN i))=(fun i=>scalar (nAST f i)):=by
   funext i;simp only [Function.comp_apply,work_scalar]
   rw [show f (pN i)=nAST f i from congrFun (n_map f) i]
 have hd:workMap f∘(fun i=>scalar (pDelta i))=(fun i=>scalar (deltaAST f i)):=by
   funext i;simp only [Function.comp_apply,work_scalar]
   rw [show f (pDelta i)=deltaAST f i from congrFun (delta_map f) i]
 rw [ht,hd,hn,work_enc,bar_map,x_map,work_enc,h0_map]
 have hu:workMap f∘(fun i:Fin (2^4)=>enc (pU i))=fun i=>enc (uAST f i):=by
   funext i
   simp only [Function.comp_apply,work_enc]
   rw [show vecMap f (pU i)=uAST f i from congrFun (u_map f) i]
 rw [hu]
 rfl
def outAST (f:P→+*B):Fin 6→B:=decode (normAST f).2
def qAST (f:P→+*B):B:=AtlasSix.rOf (outAST f)
theorem out_map (f:P→+*B):vecMap f pOut=outAST f:=by
 unfold pOut outAST
 rw [←work_decode]
 exact congrArg decode (congrArg Prod.snd (norm_map f))
theorem q_map (f:P→+*B):f pQ=qAST f:=by rw [pQ,rho_map,out_map];rfl
#print axioms norm_map
#print axioms q_map
end
end D6RationalStartupAST



