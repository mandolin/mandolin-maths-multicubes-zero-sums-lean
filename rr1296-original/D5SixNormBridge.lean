import D5CubicNormMap
namespace D5SixNormBridge
open Polynomial QuadraticAlgebra D5NormCoeffExact D5CubicNormMap D5NormDivisibility
open D5GeneralCubicRepr
variable {K:Type*}[Field K]

abbrev B (d:K):=AdjoinRoot (cubicP d)
abbrev Q (A:K):=QuadraticAlgebra K (-A) 0
abbrev Six (d A:K):=QuadraticAlgebra (B d) (-(AdjoinRoot.of (cubicP d) A)) 0
abbrev QB (d A:K):=AdjoinRoot (cubicP (QuadraticAlgebra.C d:Q A))

noncomputable def base (d A:K):B d→+*QB d A:=
  AdjoinRoot.lift ((AdjoinRoot.of (cubicP (QuadraticAlgebra.C d:Q A))).comp (algebraMap K (Q A)))
    (AdjoinRoot.root _) (by
      let P:Polynomial (Q A):=cubicP (QuadraticAlgebra.C d:Q A)
      have H:=AdjoinRoot.eval₂_root P
      change (X^3-C (QuadraticAlgebra.C d:Q A)).eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P)=0 at H
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at H
      change (X^3-C d).eval₂ ((AdjoinRoot.of P).comp (algebraMap K (Q A))) (AdjoinRoot.root P)=0
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,RingHom.comp_apply]
      exact H)

theorem base_of (d A x:K):
    base d A (AdjoinRoot.of (cubicP d) x)=AdjoinRoot.of (cubicP (QuadraticAlgebra.C d:Q A)) (QuadraticAlgebra.C x):=by
  unfold base
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk (cubicP d) (C x))=_
  rw [AdjoinRoot.lift_mk,eval₂_C]
  rfl

noncomputable def j (d A:K):QB d A:=
  AdjoinRoot.of (cubicP (QuadraticAlgebra.C d:Q A)) (⟨0,1⟩:Q A)

theorem j_sq (d A:K):(j d A)^2= -(base d A (AdjoinRoot.of (cubicP d) A)):=by
  rw [j,←map_pow,base_of,←map_neg]
  congr 1
  ext <;> simp only [pow_two,re_mul,im_mul,re_C,im_C,map_neg,zero_mul,mul_zero,add_zero,zero_add,mul_one,one_mul,re_neg,im_neg,neg_zero]

/-- Actual map that swaps the order of 'adjoin θ' and 'adjoin j'.
    No field or irreducibility assumption on either algebra. -/
noncomputable def phi (d A:K):Six d A→+*QB d A where
  toFun u:=base d A u.re+j d A*base d A u.im
  map_zero':=by simp
  map_one':=by simp
  map_add' u v:=by simp only [re_add,im_add,map_add];ring
  map_mul' u v:=by
    simp only [re_mul,im_mul,zero_mul,add_zero,map_add,map_mul,map_neg]
    linear_combination -((base d A u.im)*(base d A v.im))*j_sq d A

theorem base_quad (d A r a e:K):
    base d A (AdjoinRoot.mk (cubicP d) (quad r a e))=
      AdjoinRoot.mk (cubicP (QuadraticAlgebra.C d:Q A))
        (quad (QuadraticAlgebra.C r) (QuadraticAlgebra.C a) (QuadraticAlgebra.C e)):=by
  rw [base,AdjoinRoot.lift_mk]
  simp only [quad,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,RingHom.comp_apply]
  simp only [quad,map_add,map_mul,map_pow,AdjoinRoot.mk_C]
  rfl

theorem pair_Q (A r s:K):(⟨r,s⟩:Q A)=QuadraticAlgebra.C r+(⟨0,1⟩:Q A)*QuadraticAlgebra.C s:=by
  ext <;> simp [re_add,im_add,re_mul,im_mul]

theorem phi_quad (d A r a e g b s:K):
    phi d A ⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad g b s)⟩=
      AdjoinRoot.mk (cubicP (QuadraticAlgebra.C d:Q A)) (quad ⟨r,g⟩ ⟨a,b⟩ ⟨e,s⟩):=by
  change base d A (AdjoinRoot.mk (cubicP d) (quad r a e))+
      j d A*base d A (AdjoinRoot.mk (cubicP d) (quad g b s))=_
  rw [base_quad,base_quad,j,←AdjoinRoot.mk_C,←map_mul,←map_add]
  congr 1
  rw [pair_Q A r g,pair_Q A a b,pair_Q A e s]
  simp only [quad,map_add,map_mul]
  ring

/-- Regular cubic determinant as actual multiplicative map on six algebra. -/
noncomputable def sixNorm (d A:K):Six d A→*Q A:=
  (normMap (QuadraticAlgebra.C d:Q A)).comp (phi d A).toMonoidHom

theorem sixNorm_quad (d A r a e g b s:K):
    sixNorm d A ⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad g b s)⟩=
      N (QuadraticAlgebra.C d:Q A) ⟨r,g⟩ ⟨a,b⟩ ⟨e,s⟩:=by
  change normMap _ (phi d A _) = _
  rw [phi_quad,normMap_quad]

#print axioms base_of
#print axioms j_sq
#print axioms base_quad
#print axioms phi_quad
#print axioms sixNorm_quad
end D5SixNormBridge
