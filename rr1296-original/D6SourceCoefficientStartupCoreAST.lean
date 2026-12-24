import D6SourceCoefficientSpectralRingAST
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart AtlasD6PolyQ AtlasD6StartMap AtlasD6RingMap AtlasD6DnormMap
open AtlasRaw137 AtlasSixBridge D6Tag1DnormActual
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def xAST (f:P→+*B):Fin 6→B:=fun i=>f (vars (xIdx i))*f (C (1/12:ℚ))
def phiAST (f:P→+*B):Fin 6→B:=fun i=>f (vars (phiIdx i))
def ellAST (f:P→+*B):B:=f (vars ellIdx)*f (C (1/(DL:ℚ)))
def aAST (f:P→+*B):Fin 16→Fin 6→B:=fun j i=>f (vars (aIdx j i))*f (C (1/(DA:ℚ)))
def rAST (f:P→+*B):B:=AtlasSix.rOf (xAST f)
def tAST (f:P→+*B):Nat→B:=fun i=>if h:i<4 then f (vars (blockIdx ⟨i,h⟩ 0)) else 0
def nAST (f:P→+*B):Nat→B:=fun i=>if h:i<4 then f (vars (blockIdx ⟨i,h⟩ 1)) else 0
def deltaAST (f:P→+*B):Nat→B:=fun i=>tAST f i^2+rAST f*nAST f i
def tauAST (f:P→+*B):Fin 16→B:=fun i=>maskPrefix (tAST f) 4 i.val
def dsAST (f:P→+*B):Nat→B:=fun i=>if i<16 then maskPrefix (deltaAST f) 4 i else 0
theorem x_map (f:P→+*B):vecMap f pX=xAST f:=by funext i;simp [vecMap,pX,vX,xAST]
theorem phi_map (f:P→+*B):vecMap f pPhi=phiAST f:=rfl
theorem ell_map (f:P→+*B):f pEll=ellAST f:=by simp [pEll,vEll,ellAST]
theorem a_map (f:P→+*B):tapeMap f pA=aAST f:=by funext j i;simp [tapeMap,vecMap,pA,vA,aAST]
theorem r_map (f:P→+*B):f pR=rAST f:=by rw [pR,rho_map,x_map];rfl
theorem t_map (f:P→+*B):f∘pT=tAST f:=by
 funext i
 simp only [Function.comp_apply,pT,tAST]
 split_ifs <;> simp [vBlock]
theorem n_map (f:P→+*B):f∘pN=nAST f:=by
 funext i
 simp only [Function.comp_apply,pN,nAST]
 split_ifs <;> simp [vBlock]
theorem delta_map (f:P→+*B):f∘pDelta=deltaAST f:=by
 funext i
 simp only [Function.comp_apply,pDelta,deltaAST,map_add,map_mul,map_pow,r_map]
 rw [show f (pT i)=tAST f i from congrFun (t_map f) i,show f (pN i)=nAST f i from congrFun (n_map f) i]
theorem tau_map (f:P→+*B):f∘pTau=tauAST f:=by
 funext i
 change f (maskPrefix pT 4 i.val)=_
 rw [prefix_map,t_map]
 rfl
theorem ds_map (f:P→+*B):f∘pDs=dsAST f:=by
 funext i
 simp only [Function.comp_apply,pDs,dsAST]
 split_ifs <;> simp [prefix_map,delta_map]
def factAST (f:P→+*B)(j:Fin 4):B×B×B:=
 let t:=f (vars (blockIdx j 0))
 let n:=f (vars (blockIdx j 1))
 let p:=f (vars (blockIdx j 2))
 let y:=f (vars (blockIdx j 3))
 let z:=f (vars (blockIdx j 4))
 let l:=f (vars (blockIdx j 5))
 let N:=f (vars (blockIdx j 6))
 let k:B:=if j=3 then 4 else 16
 let r:=rAST f
 let dlt:=t^2+r*n
 let A:=l^3+k*N^3
 let C:=3*r*(p*l^2+k*z*N^2)
 let c:=3*r^2*dlt*(l*p^2+k*N*z^2)-y^2*N
 let d1:=r^2*dlt*(p^3+k*z^3)-y^2*z
 (c,dlt*C*d1,A*dlt*r*d1*d1)
theorem fact_map (f:P→+*B)(j:Fin 4):
 (f (vFact vars pR j).1,f (vFact vars pR j).2.1,f (vFact vars pR j).2.2)=factAST f j:=by
 unfold vFact factAST vBlock
 split_ifs <;> simp [r_map,map_ofNat]
def pairAST (f:P→+*B)(n:Nat):B×B:=
 AtlasPolynomialLift.newt (fun i=>f (C ((i:ℚ)⁻¹))) (rAST f)
 (AtlasPolynomialLift.tr4 (rAST f) (fun j=>(factAST f j).1) (fun j=>(factAST f j).2.1) (fun j=>(factAST f j).2.2)) n
theorem pair_map (f:P→+*B)(n:Nat):
 D6RationalSpectralAST.pairMap f (pPair vars pR n)=pairAST f n:=by
 unfold pPair pairAST
 rw [D6RationalSpectralAST.spectral_pair_map,r_map]
 have h1: f∘(fun j=>(vFact vars pR j).1)=fun j=>(factAST f j).1:=funext fun j=>congrArg Prod.fst (fact_map f j)
 have h2: f∘(fun j=>(vFact vars pR j).2.1)=fun j=>(factAST f j).2.1:=funext fun j=>congrArg (fun p=>p.2.1) (fact_map f j)
 have h3: f∘(fun j=>(vFact vars pR j).2.2)=fun j=>(factAST f j).2.2:=funext fun j=>congrArg (fun p=>p.2.2) (fact_map f j)
 rw [h1,h2,h3]
 rfl
def eAST (f:P→+*B)(j:Fin 82):B:=(pairAST f j.val).1+rAST f*(pairAST f j.val).2
def epAST (f:P→+*B)(j:Fin 82):B:=(pairAST f j.val).2
theorem e_map (f:P→+*B):f∘pE vars pR=eAST f:=by
 funext j
 have h:=pair_map f j.val
 simp only [D6RationalSpectralAST.pairMap] at h
 simp only [Function.comp_apply,pE,eAST,map_add,map_mul,r_map]
 exact congrArg (fun a=>a.1+rAST f*a.2) h
theorem ep_map (f:P→+*B):f∘pEp vars pR=epAST f:=by
 funext j
 exact congrArg Prod.snd (pair_map f j.val)
#print axioms fact_map
#print axioms pair_map
#print axioms e_map
#print axioms ep_map
end
end D6RationalStartupAST


