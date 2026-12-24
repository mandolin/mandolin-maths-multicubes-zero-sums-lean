import D6SourceCoefficientActualSpectrum
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial Matrix AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor
noncomputable section
def iPhi:Fin 6→LocalPI:=iVar∘phiIdx
def iA:Fin 16→Fin 6→LocalPI:=fun j i=>iVar (aIdx j i)
def iT (j:Fin 4):LocalPI:=iVar (blockIdx j 0)
def iBlock (j:Fin 4)(i:Fin 7):LocalPI:=if i=0 then 2*iVar (blockIdx j i)-1 else if i=1 then 4*iVar (blockIdx j i) else iVar (blockIdx j i)
def iBar:Fin 6→LocalPI:=(newMat iX).adjugate *ᵥ AtlasSix.one6
def iGamma:LocalPI:=AtlasSix.dot6 iPhi iBar
def iCfactor (j:Fin 4):LocalPI:=
 let r:=iR
 let t:=iBlock j 0
 let n:=iBlock j 1
 let P:=iBlock j 2
 let Y:=iBlock j 3
 let Z:=iBlock j 4
 let L:=iBlock j 5
 let N:=iBlock j 6
 let k:LocalPI:=if j=3 then 4 else 16
 3*r^2*(t^2+r*n)*(L*P^2+k*N*Z^2)-Y^2*N
def iE1:LocalPI:=iCfactor 0*iCfactor 1*iCfactor 2*iCfactor 3
def iAct (j:Fin 16):LocalPI:=∏ i:Fin 4,if j.val.testBit i.val then iT i else 1
def iDev:Fin 6→LocalPI:=fun i=>∑ j:Fin 16,iAct j*iA j i
def iZ:Fin 6→LocalPI:=AtlasSix.one6+iE1•iDev
def iRho:LocalPI:=AtlasSix.dot6 iPhi (newMul iBar iZ)
def iC:LocalPI:=iGamma-iRho+iR*iVar 136
def iSigma (j:Fin 4):LocalPI:=iT j^2-iT j+iR*iVar (blockIdx j 1)
def iJ:Fin 6→LocalPI:=AtlasJacobiTransport.J (newMat iX) iPhi iZ
theorem ev_iPhi (v:Fin 364→ℤ):MvPolynomial.eval v∘iPhi=newPhi (v137 v):=by funext i;exact ev_iVar v _
theorem ev_iA (v:Fin 364→ℤ)(j:Fin 16):MvPolynomial.eval v∘iA j=newA (v137 v) j:=by funext i;exact ev_iVar v _
theorem ev_iT (v:Fin 364→ℤ)(j:Fin 4):MvPolynomial.eval v (iT j)=tInput (v137 v) j:=ev_iVar v _
theorem ev_iBlock (v:Fin 364→ℤ)(j:Fin 4)(i:Fin 7):MvPolynomial.eval v (iBlock j i)=blockInt (v137 v) j i:=by
 unfold iBlock blockInt
 split_ifs <;> simp [ev_iVar]
theorem one6_map {A B:Type*}[CommRing A][CommRing B](f:A→+*B):f∘(AtlasSix.one6:Fin 6→A)=AtlasSix.one6:=by
 funext i
 fin_cases i <;> simp [AtlasSix.one6]
theorem dot6_map {A B:Type*}[CommRing A][CommRing B](f:A→+*B)(a b:Fin 6→A):
 f (AtlasSix.dot6 a b)=AtlasSix.dot6 (f∘a) (f∘b):=by simp [AtlasSix.dot6,map_sum,Function.comp_def]
theorem ev_iBar (v:Fin 364→ℤ):MvPolynomial.eval v∘iBar=barInt (v137 v):=by
 unfold iBar barInt
 funext j
 change MvPolynomial.eval v (((newMat iX).adjugate *ᵥ AtlasSix.one6) j)=_
 rw [RingHom.map_mulVec]
 change ((MvPolynomial.eval v).mapMatrix (newMat iX).adjugate *ᵥ (MvPolynomial.eval v∘(AtlasSix.one6:Fin 6→LocalPI))) j=_
 rw [RingHom.map_adjugate,newMat_map,ev_iX]
 change ((newMat (newX (v137 v))).adjugate *ᵥ (MvPolynomial.eval v∘(AtlasSix.one6:Fin 6→LocalPI))) j=_
 rw [one6_map]
theorem ev_iGamma (v:Fin 364→ℤ):MvPolynomial.eval v iGamma=gammaInt (v137 v):=by
 unfold iGamma gammaInt
 rw [dot6_map,ev_iPhi,ev_iBar]
theorem ev_iCfactor (v:Fin 364→ℤ)(j:Fin 4):MvPolynomial.eval v (iCfactor j)=cFactorInt (v137 v) j:=by
 unfold iCfactor cFactorInt
 dsimp only
 split_ifs <;> simp only [map_mul,map_pow,map_sub,map_add,map_ofNat,ev_iR,ev_iBlock]
theorem ev_iE1 (v:Fin 364→ℤ):MvPolynomial.eval v iE1=e1Int (v137 v):=by simp [iE1,e1Int,ev_iCfactor]
theorem ev_iAct (v:Fin 364→ℤ)(j:Fin 16):MvPolynomial.eval v (iAct j)=AtlasDyadic.actInt (tInput (v137 v)) j:=by
 unfold iAct AtlasDyadic.actInt
 rw [map_prod]
 apply Finset.prod_congr rfl
 intro i hi
 split_ifs <;> simp [ev_iT]
theorem ev_iDev (v:Fin 364→ℤ):MvPolynomial.eval v∘iDev=devInt (v137 v):=by
 funext i
 unfold iDev devInt
 simp only [Function.comp_apply,map_sum,map_mul,ev_iAct]
 apply Finset.sum_congr rfl
 intro j hj
 rw [show MvPolynomial.eval v (iA j i)=newA (v137 v) j i from ev_iVar v _]
theorem ev_iZ (v:Fin 364→ℤ):MvPolynomial.eval v∘iZ=zInt (v137 v):=by
 funext i
 unfold iZ zInt
 simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,ev_iE1]
 rw [show MvPolynomial.eval v (iDev i)=devInt (v137 v) i from congrFun (ev_iDev v) i]
 exact congrArg (fun a=>a+e1Int (v137 v)*devInt (v137 v) i) (congrFun (one6_map (MvPolynomial.eval v)) i)
theorem ev_iRho (v:Fin 364→ℤ):MvPolynomial.eval v iRho=rhoInt (v137 v):=by
 unfold iRho rhoInt
 rw [dot6_map,newMul_map,ev_iPhi,ev_iBar,ev_iZ]
theorem ev_iC (v:Fin 364→ℤ):MvPolynomial.eval v iC=cInt (v137 v):=by
 unfold iC cInt
 simp only [map_add,map_sub,map_mul,ev_iGamma,ev_iRho,ev_iR,ev_iVar]
theorem ev_iSigma (v:Fin 364→ℤ)(j:Fin 4):MvPolynomial.eval v (iSigma j)=sigmaInt (v137 v) j:=by
 unfold iSigma sigmaInt
 simp only [map_add,map_sub,map_mul,map_pow,ev_iT,ev_iR,ev_iVar]
theorem ev_iJ (v:Fin 364→ℤ):MvPolynomial.eval v∘iJ=jInt (v137 v):=by
 funext j
 unfold iJ jInt
 change MvPolynomial.eval v (AtlasJacobiTransport.J (newMat iX) iPhi iZ j)=_
 rw [AtlasJacobiTransport.J_map]
 change AtlasJacobiTransport.J ((MvPolynomial.eval v).mapMatrix (newMat iX)) _ _ j=_
 rw [newMat_map,ev_iX,ev_iPhi,ev_iZ]
#print axioms ev_iBar
#print axioms ev_iZ
#print axioms ev_iC
#print axioms ev_iSigma
#print axioms ev_iJ
end
end AtlasD6CoefficientActual


