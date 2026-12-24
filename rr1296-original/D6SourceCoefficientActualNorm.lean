import D6SourceCoefficientActualStartupPhys
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap AtlasD6DnormMap D6ActualJbase
noncomputable section
theorem scalar_eq_hom (a:PP):scalar a=scalarHom a:=rfl
theorem twoHalfPP:(2:PP)*MvPolynomial.C (1/2:ℚ)=1:=by
 simpa only [map_mul,map_ofNat,map_one] using congrArg (MvPolynomial.C:ℚ→+*PP) (show (2:ℚ)*(1/2)=1 by norm_num)
theorem fourQuarterPP:(4:PP)*MvPolynomial.C (1/4:ℚ)=1:=by
 simpa only [map_mul,map_ofNat,map_one] using congrArg (MvPolynomial.C:ℚ→+*PP) (show (4:ℚ)*(1/4)=1 by norm_num)
def tCenterP (j:Nat):WP364:=scalar ((liftP (pT j)+1)*MvPolynomial.C (1/2:ℚ))
def nCenterP (j:Nat):WP364:=scalar (liftP (pN j)*MvPolynomial.C (1/4:ℚ))
def dCenterP (j:Nat):WP364:=scalar ((liftP (pDelta j)-1)*MvPolynomial.C (1/4:ℚ))
theorem t_center_algebra (a:PP):2*((a+1)*MvPolynomial.C (1/2:ℚ))-1=a:=by linear_combination (a+1)*twoHalfPP
theorem n_center_algebra (a:PP):4*(a*MvPolynomial.C (1/4:ℚ))=a:=by linear_combination a*fourQuarterPP
theorem d_center_algebra (a:PP):4*((a-1)*MvPolynomial.C (1/4:ℚ))+1=a:=by linear_combination (a-1)*fourQuarterPP
theorem t_center_strip (a:PP):((2*a-1+1)*MvPolynomial.C (1/2:ℚ))=a:=by linear_combination a*twoHalfPP
theorem n_center_strip (a:PP):((4*a)*MvPolynomial.C (1/4:ℚ))=a:=by linear_combination a*fourQuarterPP
theorem d_center_strip (a:PP):((4*a+1-1)*MvPolynomial.C (1/4:ℚ))=a:=by linear_combination a*fourQuarterPP
theorem tCenterP_mem (j:Nat)(hj:j<4):tCenterP j∈intOrderP:=by
 unfold tCenterP
 have h:=coeff_pT_phys ⟨j,hj⟩
 change liftP (pT j)=2*localCoeffCast (iT ⟨j,hj⟩)-1 at h
 rw [h,t_center_strip]
 exact scalarP_mem _
theorem nCenterP_mem (j:Nat)(hj:j<4):nCenterP j∈intOrderP:=by
 unfold nCenterP
 have h:=coeff_pN_phys ⟨j,hj⟩
 change liftP (pN j)=4*localCoeffCast (iVar (blockIdx ⟨j,hj⟩ 1)) at h
 rw [h,n_center_strip]
 exact scalarP_mem _
theorem dCenterP_mem (j:Nat)(hj:j<4):dCenterP j∈intOrderP:=by
 unfold dCenterP
 have h:=coeff_pDelta_phys ⟨j,hj⟩
 change liftP (pDelta j)=4*localCoeffCast (iSigma ⟨j,hj⟩)+1 at h
 rw [h,d_center_strip]
 exact scalarP_mem _
theorem scalarT_generic0 {S:Type*}[CommRing S](g:PP→+*S)(a:PP):g a=2*g ((a+1)*MvPolynomial.C (1/2:ℚ))-1:=by
 rw [←map_ofNat g 2,←map_mul,←map_one g,←map_sub,t_center_algebra]
theorem scalarN_generic0 {S:Type*}[CommRing S](g:PP→+*S)(a:PP):g a=4*g (a*MvPolynomial.C (1/4:ℚ)):=by
 rw [←map_ofNat g 4,←map_mul,n_center_algebra]
theorem scalarDelta_generic0 {S:Type*}[CommRing S](g:PP→+*S)(a:PP):g a=4*g ((a-1)*MvPolynomial.C (1/4:ℚ))+1:=by
 rw [←map_ofNat g 4,←map_mul,←map_one g,←map_add,d_center_algebra]
theorem scalarT_generic (a:PP):scalar a=2*scalar ((a+1)*MvPolynomial.C (1/2:ℚ))-1:=scalarT_generic0 scalarHom a
theorem scalarN_generic (a:PP):scalar a=4*scalar (a*MvPolynomial.C (1/4:ℚ)):=scalarN_generic0 scalarHom a
theorem scalarDelta_generic (a:PP):scalar a=4*scalar ((a-1)*MvPolynomial.C (1/4:ℚ))+1:=scalarDelta_generic0 scalarHom a
theorem scalarT_source (j:Nat):scalar (liftP (pT j))=2*tCenterP j-1:=scalarT_generic _
theorem scalarN_source (j:Nat):scalar (liftP (pN j))=4*nCenterP j:=scalarN_generic _
theorem scalarDelta_source (j:Nat):scalar (liftP (pDelta j))=4*dCenterP j+1:=scalarDelta_generic _
theorem actualNO_coeff_center:
 Prod.map (workMap liftP) (workMap liftP) pNO=
 centerNO tCenterP dCenterP nCenterP (intEncP iBar) 4 (fun k=>intEncP (iU k)) (intEncP iH):=by
 unfold pNO
 rw [actualNO_map]
 have ht:workMap liftP∘(fun i=>scalar (pT i))=fun i=>2*tCenterP i-1:=by
   funext i
   rw [Function.comp_apply,work_scalar,scalarT_source]
 have hd:workMap liftP∘(fun i=>scalar (pDelta i))=fun i=>4*dCenterP i+1:=by
   funext i
   rw [Function.comp_apply,work_scalar,scalarDelta_source]
 have hn:workMap liftP∘(fun i=>scalar (pN i))=fun i=>4*nCenterP i:=by
   funext i
   rw [Function.comp_apply,work_scalar,scalarN_source]
 have hu:workMap liftP∘(fun i:Fin (2^4)=>enc (pU i))=centerEmbed (scalar (MvPolynomial.C (1/2:ℚ):PP)) 4 (fun k=>intEncP (iU k)):=funext coeff_pU_phys
 rw [ht,hd,hn,hu,coeff_pBar_phys,coeff_pH_phys,actualNO_center _ halfWP_eq]
theorem actualNO_coeff_mem:(workMap liftP pNO.1)∈intOrderP ∧ (workMap liftP pNO.2)∈intOrderP:=by
 have h:=actualNO_coeff_center
 have h1:=congrArg Prod.fst h
 have h2:=congrArg Prod.snd h
 change workMap liftP pNO.1=_ at h1
 change workMap liftP pNO.2=_ at h2
 rw [h1,h2]
 exact centerNO_mem_lt intOrderP tCenterP dCenterP nCenterP (intEncP iBar) ⟨_,rfl⟩ 4 tCenterP_mem dCenterP_mem nCenterP_mem (fun k=>intEncP (iU k)) (fun _=>⟨_,rfl⟩) (intEncP iH) ⟨_,rfl⟩
theorem coeff_pQ364:hasIntegralCoeffs pQ364:=by
 unfold pQ364 pQ pOut
 rw [rho_map,←work_decode]
 exact normP_mem _ actualNO_coeff_mem.2
#print axioms actualNO_coeff_center
#print axioms actualNO_coeff_mem
#print axioms coeff_pQ364
end
end AtlasD6CoefficientActual








