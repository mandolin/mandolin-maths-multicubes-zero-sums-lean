import D5ActualCubicFactors
import D5SameHasseIntegerOuter
namespace D5ActualHasseCRT
open Polynomial D5ResidueCubic D5NormCoeffExact QuadraticAlgebra
open D5SixNormBridge D5OuterLocalBridge
variable {K:Type*}[Field K]

/-- If factorwise local or global quadratic norm witnesses exist in the
    actual irreducible factors, their CRT combination is the exact
    original six-dimensional norm witness. -/
theorem norm_CRT {ι:Type*}[Fintype ι](d A C0 Z:K)(f:ι→Polynomial K)
    (hprod:∏ i,f i=cub d)(hc:Pairwise fun i j=>IsCoprime (f i) (f j))
    (h:∀ i,∃ a b:AdjoinRoot (f i),a^2+AdjoinRoot.mk (f i) (C A)*b^2=
      AdjoinRoot.mk (f i) (C C0*(C Z-X))) :
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  classical
  choose a b hab using h
  let e:=cubCRT d f hprod hc
  let r:AdjoinRoot (cub d):=e.symm a
  let s:AdjoinRoot (cub d):=e.symm b
  have H:r^2+AdjoinRoot.mk (cub d) (C A)*s^2=AdjoinRoot.mk (cub d) (C C0*(C Z-X)):=by
    apply e.injective
    rw [map_add,map_mul,map_pow,map_pow]
    rw [show e r=a from e.apply_symm_apply a,show e s=b from e.apply_symm_apply b]
    funext i
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    rw [cubCRT_mk d f hprod hc,cubCRT_mk d f hprod hc]
    exact hab i
  let rr:B d:=r
  let ss:B d:=s
  let w:Six d A:=⟨rr,ss⟩
  refine ⟨w,?_⟩
  ext
  · simp only [w,re_mul,re_star,im_star,zero_mul,add_zero,zero_sub,beta]
    change rr*rr+(-(AdjoinRoot.of (cubicP d) A))*ss*(-ss)=_
    change _=AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))
    have H0:AdjoinRoot.mk (cub d) (C C0*(C Z-X))=
      AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
      simp only [map_mul,map_sub,AdjoinRoot.mk_C]
      rfl
    rw [←H0,←H]
    change r*r+-AdjoinRoot.mk (cub d) (C A)*s*(-s)=_
    ring
  · simp [w,beta,im_mul,im_star,re_star] <;> ring

#print axioms norm_CRT
end D5ActualHasseCRT

