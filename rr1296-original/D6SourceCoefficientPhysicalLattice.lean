import D6SourceCoefficientActualRaw
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasIntegralBasis AtlasSixBridge AtlasD6RingMap D6ActualJbase
noncomputable section
abbrev WP364:=WorkSix PP
def oldP (x:Fin 6→LocalPI):Fin 6→PP:=fun i=>C (1/2:ℚ)*k2 (localCoeffCast∘x) i
def intEncP (x:Fin 6→LocalPI):WP364:=enc (oldP x)
theorem eval_oldP (v:Fin 364→ℤ)(x:Fin 6→LocalPI):
 vecMap (ev v) (oldP x)=old (castVec (MvPolynomial.eval v∘x)):=by
 funext i
 have hhalf:ev v (C ((2:ℚ)⁻¹))=1/2:=by simp [ev,one_div]
 fin_cases i <;> simp [vecMap,oldP,old,k2,ev_cast_local,castVec,Function.comp_def,map_ofNat] <;> rw [hhalf] <;> ring
theorem eval_intEncP (v:Fin 364→ℤ)(x:Fin 6→LocalPI):
 workMap (ev v) (intEncP x)=intEnc (MvPolynomial.eval v∘x):=by
 unfold intEncP intEnc
 rw [work_enc,eval_oldP]
theorem work_grid_ext (a b:WP364)(h:∀v:Fin 364→ℤ,workMap (ev v) a=workMap (ev v) b):a=b:=by
 have he:decode a=decode b:=by
   funext i
   apply coeff_eq_of_eval
   intro v
   have hh:=congrArg (fun z:W=>decode z i) (h v)
   simpa only [work_decode,vecMap] using hh
 rw [←enc_decode a,←enc_decode b,he]
theorem intEncP_zero : intEncP 0=0:=by
 apply work_grid_ext
 intro v
 rw [eval_intEncP,map_zero]
 have h:MvPolynomial.eval v∘(0:Fin 6→LocalPI)=0:=by funext i;simp
 rw [h,intEnc_zero]
theorem intEncP_one : intEncP (AtlasSix.one6:Fin 6→LocalPI)=1:=by
 apply work_grid_ext
 intro v
 rw [eval_intEncP,map_one]
 have h:MvPolynomial.eval v∘(AtlasSix.one6:Fin 6→LocalPI)=AtlasSix.one6:=by funext i;fin_cases i <;> simp [AtlasSix.one6]
 rw [h,intEnc_one]
theorem intEncP_add (x y:Fin 6→LocalPI):intEncP (x+y)=intEncP x+intEncP y:=by
 apply work_grid_ext
 intro v
 rw [map_add,eval_intEncP,eval_intEncP,eval_intEncP]
 have h:MvPolynomial.eval v∘(x+y)=(MvPolynomial.eval v∘x)+(MvPolynomial.eval v∘y):=by funext i;simp [Function.comp_def]
 rw [h,intEnc_add]
theorem intEncP_neg (x:Fin 6→LocalPI):intEncP (-x)=-intEncP x:=by
 apply work_grid_ext
 intro v
 rw [map_neg,eval_intEncP,eval_intEncP]
 have h:MvPolynomial.eval v∘(-x)= -(MvPolynomial.eval v∘x):=by funext i;simp [Function.comp_def]
 rw [h,intEnc_neg]
theorem intEncP_mul (x y:Fin 6→LocalPI):intEncP (newMul x y)=intEncP x*intEncP y:=by
 apply work_grid_ext
 intro v
 rw [map_mul,eval_intEncP,eval_intEncP,eval_intEncP,newMul_map,intEnc_mul]
def intOrderP:Subring WP364 where
 carrier:=Set.range intEncP
 zero_mem':=⟨0,intEncP_zero⟩
 one_mem':=⟨AtlasSix.one6,intEncP_one⟩
 add_mem':=by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨x+y,intEncP_add x y⟩
 mul_mem':=by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨newMul x y,intEncP_mul x y⟩
 neg_mem':=by rintro _ ⟨x,rfl⟩;exact ⟨-x,intEncP_neg x⟩
theorem scalarP_mem (a:LocalPI):scalar (localCoeffCast a)∈intOrderP:=by
 refine ⟨a•AtlasSix.one6,?_⟩
 apply work_grid_ext
 intro v
 rw [eval_intEncP,work_scalar,ev_cast_local]
 have h:MvPolynomial.eval v∘(a•(AtlasSix.one6:Fin 6→LocalPI))=MvPolynomial.eval v a•AtlasSix.one6:=by
   funext i
   fin_cases i <;> simp [AtlasSix.one6,Function.comp_def,Pi.smul_apply,smul_eq_mul]
 rw [h,intEnc_scalar]
theorem decodeP0_mem (x:WP364)(hx:x∈intOrderP):hasIntegralCoeffs (decode x 0):=by
 obtain ⟨a,rfl⟩:=hx
 unfold intEncP
 rw [decode_enc]
 refine ⟨a 0-a 3,?_⟩
 have hh:(2:PP)*C (1/2:ℚ)=1:=by
   simpa only [map_mul,map_ofNat,map_one] using congrArg (C:ℚ→+*PP) (show (2:ℚ)*(1/2)=1 by norm_num)
 simp [oldP,k2,Function.comp_def]
 simp only [one_div] at hh ⊢
 linear_combination (localCoeffCast (a 3)-localCoeffCast (a 0))*hh
theorem normP_mem (x:WP364)(hx:x∈intOrderP):hasIntegralCoeffs (AtlasSix.rOf (decode x)):=by
 obtain ⟨a,rfl⟩:=hx
 unfold intEncP
 rw [decode_enc]
 refine ⟨(newMat a).det,?_⟩
 apply coeff_eq_of_eval
 intro v
 rw [ev_cast_local,RingHom.map_det,newMat_map]
 have h:=AtlasD6StartMap.rho_map (ev v) (oldP a)
 rw [eval_oldP] at h
 rw [h]
 exact (r_integral (MvPolynomial.eval v∘a)).symm
#print axioms intOrderP
#print axioms scalarP_mem
#print axioms normP_mem
end
end AtlasD6CoefficientActual




