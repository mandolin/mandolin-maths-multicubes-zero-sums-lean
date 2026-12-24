import D5CayleyUnitNonzero
namespace D5CayleyOneBadDerivative
open D5CayleyDegree D5CayleyEval QuadraticAlgebra
variable {K:Type*}[Field K]

/-- First-order Cayley calculation in K[ε]/ε². It avoids an auxiliary
    algebraic closure and explicitly exhibits the linear coefficient. -/
theorem dual_bad (d A:K)(r s:Tri K):
    let Q:=QuadraticAlgebra K 0 0
    let i:K→+*Q:=algebraMap K Q
    let L:Tri Q:=⟨0,⟨0,1⟩,0⟩
    (bad (i d) (i A) (mapTri i r) (mapTri i s) L).im =
      2*(r.e*r.r-r.a^2+A*(s.e*s.r-s.a^2)):=by
  dsimp [bad,Dpoly,Rnum,Snum,D5CayleyDegree.norm,D5NormDivisibility.N,delta,mul,adj,one,add,sub,scale,mapTri]
  simp [pow_succ,re_mul,im_mul,re_sub,im_sub,re_add,im_add,re_zero,im_zero,re_one,im_one,
    QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,QuadraticAlgebra.algebraMap_eq]
  ring

/-- Nonsplit one-bad-root case: actual triple pair necessarily has a
    nonzero linear coefficient; anisotropy forbids a second vanishing.
    The degree-18 Cayley polynomial is therefore nonzero already over K. -/
theorem one_bad_nonzero (α A C0:K)(r s:Tri K)
    (hα:α≠0)(h2K:(2:K)≠0)(h3:(3:K)≠0)(hC:C0≠0)
    (hAn:∀ x y:K,x^2+A*y^2=0→x=0∧y=0)
    (hr:r.r+α*r.a+α^2*r.e=0)(hs:s.r+α*s.a+α^2*s.e=0)
    (h1:2*r.r*r.a+α^3*r.e^2+A*(2*s.r*s.a+α^3*s.e^2)= -C0)
    (h2:r.a^2+2*r.r*r.e+A*(s.a^2+2*s.r*s.e)=0):
    let rP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.C r.r,MvPolynomial.C r.a,MvPolynomial.C r.e⟩
    let sP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.C s.r,MvPolynomial.C s.a,MvPolynomial.C s.e⟩
    let LP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2⟩
    bad (MvPolynomial.C (α^3)) (MvPolynomial.C A) rP sP LP≠0:=by
  have hNZ:r.a^2+A*s.a^2≠0:=by
    intro H
    obtain ⟨hra,hsa⟩:=hAn _ _ H
    have hE:(2*α^2)*(r.e^2+A*s.e^2)=0:=by
      linear_combination -h2+2*r.e*hr+2*A*s.e*hs-(2*α*r.e-r.a)*hra-A*(2*α*s.e-s.a)*hsa
    have H0:r.e^2+A*s.e^2=0:=(mul_eq_zero.mp hE).resolve_left (mul_ne_zero h2K (pow_ne_zero _ hα))
    obtain ⟨hre,hse⟩:=hAn _ _ H0
    rw [hra,hsa,hre,hse] at h1
    simp at h1
    exact hC h1
  have Hlin:2*(r.e*r.r-r.a^2+A*(s.e*s.r-s.a^2))= -(3*(r.a^2+A*s.a^2)):=by
    linear_combination h2
  have Hnz:2*(r.e*r.r-r.a^2+A*(s.e*s.r-s.a^2))≠0:=by rw [Hlin];exact neg_ne_zero.mpr (mul_ne_zero h3 hNZ)
  let Q:=QuadraticAlgebra K 0 0
  let i:K→+*Q:=algebraMap K Q
  let L:Tri Q:=⟨0,⟨0,1⟩,0⟩
  let v:Fin 3→Q:= ![L.r,L.a,L.e]
  let rP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.C r.r,MvPolynomial.C r.a,MvPolynomial.C r.e⟩
  let sP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.C s.r,MvPolynomial.C s.a,MvPolynomial.C s.e⟩
  let LP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2⟩
  have H: MvPolynomial.eval₂Hom i v (bad (MvPolynomial.C (α^3)) (MvPolynomial.C A) rP sP LP)=
      bad (i (α^3)) (i A) (mapTri i r) (mapTri i s) L:=by
    rw [map_bad (MvPolynomial.eval₂Hom i v)]
    cases r <;> cases s <;> simp [mapTri,rP,sP,LP,v,L,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X]
  change bad (MvPolynomial.C (α^3)) (MvPolynomial.C A) rP sP LP≠0
  intro h
  rw [h,_root_.map_zero] at H
  have J:=congrArg QuadraticAlgebra.im H
  rw [im_zero,dual_bad] at J
  exact Hnz J.symm

#print axioms dual_bad
#print axioms one_bad_nonzero
end D5CayleyOneBadDerivative
