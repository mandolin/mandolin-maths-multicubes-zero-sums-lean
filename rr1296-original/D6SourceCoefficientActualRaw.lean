import D6SourceMixedCoefficient22Ports
import D6SourceCoefficientSpectralUniversal
import D6CleanDenseSpecialization
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial Matrix AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasDyadic
noncomputable section
theorem coeff_eq_of_eval (a b:PP)(h:∀v:Fin 364→ℤ,ev v a=ev v b):a=b:=by
 apply sub_eq_zero.mp
 apply AtlasD6DenseSpecialization.int_grid_zero
 intro v
 change ev v (a-b)=0
 rw [map_sub,h,sub_self]
theorem ev_cast_local (v:Fin 364→ℤ)(p:LocalPI):ev v (localCoeffCast p)=((MvPolynomial.eval v p:ℤ):ℚ):=by
 have h:(ev v).comp localCoeffCast=(Int.castRingHom ℚ).comp (MvPolynomial.eval v):=by
   ext i
   · simp [ev,localCoeffCast]
   · simp [ev,localCoeffCast]
 exact congrArg (fun f:LocalPI→+*ℚ=>f p) h
theorem hasIntegral_C (z:ℤ):hasIntegralCoeffs (MvPolynomial.C (z:ℚ)):=⟨MvPolynomial.C z,by simp [localCoeffCast]⟩
theorem hasIntegral_nat (z:Nat):hasIntegralCoeffs (z:PP):=⟨(z:LocalPI),by simp [localCoeffCast]⟩
theorem hasIntegral_add {x y:PP}(hx:hasIntegralCoeffs x)(hy:hasIntegralCoeffs y):hasIntegralCoeffs (x+y):=by
 obtain ⟨a,rfl⟩:=hx
 obtain ⟨b,rfl⟩:=hy
 exact ⟨a+b,map_add _ _ _⟩
theorem hasIntegral_sub {x y:PP}(hx:hasIntegralCoeffs x)(hy:hasIntegralCoeffs y):hasIntegralCoeffs (x-y):=by
 obtain ⟨a,rfl⟩:=hx
 obtain ⟨b,rfl⟩:=hy
 exact ⟨a-b,map_sub _ _ _⟩
theorem hasIntegral_mul {x y:PP}(hx:hasIntegralCoeffs x)(hy:hasIntegralCoeffs y):hasIntegralCoeffs (x*y):=by
 obtain ⟨a,rfl⟩:=hx
 obtain ⟨b,rfl⟩:=hy
 exact ⟨a*b,map_mul _ _ _⟩
theorem hasIntegral_pow {x:PP}(hx:hasIntegralCoeffs x)(n:Nat):hasIntegralCoeffs (x^n):=by
 obtain ⟨a,rfl⟩:=hx
 exact ⟨a^n,map_pow _ _ _⟩
theorem newMul_map {A B:Type*}[CommRing A][CommRing B](f:A→+*B)(x y:Fin 6→A):
 f∘newMul x y=newMul (f∘x) (f∘y):=by
 funext i
 fin_cases i <;> simp [newMul,Function.comp_def,map_ofNat]
theorem newMat_map {A B:Type*}[CommRing A][CommRing B](f:A→+*B)(x:Fin 6→A):
 f.mapMatrix (newMat x)=newMat (f∘x):=by
 ext i j
 unfold newMat
 change f (newMul x (Pi.single j 1) i)=_
 rw [show f (newMul x (Pi.single j 1) i)=newMul (f∘x) (f∘Pi.single j 1) i from congrFun (newMul_map f x (Pi.single j 1)) i]
 congr 1
 funext k
 by_cases hk:k=j <;> simp [Pi.single_apply,hk,Function.comp_def]
def iVar (i:Fin 137):LocalPI:=MvPolynomial.X ⟨i.val,by omega⟩
def iX:Fin 6→LocalPI:=iVar∘xIdx
def iR:LocalPI:=(newMat iX).det
theorem ev_iVar (v:Fin 364→ℤ)(i:Fin 137):MvPolynomial.eval v (iVar i)=v137 v i:=by simp [iVar,v137]
theorem ev_iX (v:Fin 364→ℤ):MvPolynomial.eval v∘iX=newX (v137 v):=by funext i;exact ev_iVar v _
theorem ev_iR (v:Fin 364→ℤ):MvPolynomial.eval v iR=rInt (v137 v):=by
 unfold iR rInt
 rw [RingHom.map_det,newMat_map,ev_iX]
theorem coeff_pR_exact:localCoeffCast iR=liftP pR:=by
 apply coeff_eq_of_eval
 intro v
 rw [ev_cast_local,ev_iR,liftP_eval,evalR,r_exact]
theorem coeff_pR:hasIntegralCoeffs (liftP pR):=⟨iR,coeff_pR_exact⟩
def iEmbed (i:Fin 137):LocalPI:=
 if h:i.val<6 then 6*AtlasDyadic.k2 (fun j=>iVar (xIdx j)) ⟨i.val,h⟩
 else if h:i.val<12 then phiOld (fun j=>iVar (phiIdx j)) ⟨i.val-6,by omega⟩
 else if h:i.val<40 then
  let j:Fin 4:=⟨(i.val-12)/7,by omega⟩
  let k:Fin 7:=⟨(i.val-12)%7,by omega⟩
  if k=0 then 2*iVar (blockIdx j k)-1 else if k=1 then 4*iVar (blockIdx j k) else iVar (blockIdx j k)
 else if h:i.val<136 then
  let k:Fin 16:=⟨(i.val-40)/6,by omega⟩
  let l:Fin 6:=⟨(i.val-40)%6,by omega⟩
  ∑ j:Fin 16,if AtlasDyadic.subset k j then AtlasDyadic.k2 (fun i=>iVar (aIdx j i)) l*(DA/2^(AtlasDyadic.bitCount j+1):Nat) else 0
 else iVar 136*(DL:Nat)
theorem coeff_k2 (a:Fin 6→Fin 137)(j:Fin 6):
 localCoeffCast (AtlasDyadic.k2 (fun k=>iVar (a k)) j)=AtlasDyadic.k2 (fun k=>vr (a k)) j:=by
 fin_cases j <;> simp [AtlasDyadic.k2,localCoeffCast,iVar,vr]
theorem coeff_phi (j:Fin 6):
 localCoeffCast (phiOld (fun k=>iVar (phiIdx k)) j)=phiOld (fun k=>vr (phiIdx k)) j:=by
 fin_cases j <;> simp [phiOld,localCoeffCast,iVar,vr]
theorem coeff_iEmbed (i:Fin 137):localCoeffCast (iEmbed i)=pEmbed i:=by
 unfold iEmbed pEmbed
 split_ifs
 · rw [map_mul,map_ofNat,coeff_k2]
 · exact coeff_phi _
 · dsimp only
   split_ifs <;> simp [iVar,vr,localCoeffCast]
 · rw [map_sum]
   apply Finset.sum_congr rfl
   intro j hj
   split_ifs
   · rw [map_mul,map_natCast,coeff_k2]
   · simp
 · simp [iVar,vr,localCoeffCast]
theorem coeff_pEmbed (i:Fin 137):hasIntegralCoeffs (pEmbed i):=⟨iEmbed i,coeff_iEmbed i⟩
#print axioms coeff_eq_of_eval
#print axioms coeff_pR_exact
#print axioms coeff_iEmbed
end
end AtlasD6CoefficientActual

