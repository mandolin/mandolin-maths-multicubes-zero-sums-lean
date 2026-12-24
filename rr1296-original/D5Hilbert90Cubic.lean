import D5Hilbert90Scalar
import D5GeneralCubicRepr
namespace D5Hilbert90Cubic
open Polynomial D5CayleyDegree D5CayleyActual D5CayleyEval D5TriRootEval
open D5CayleyGlue D5CayleyUnitNonzero D5Hilbert90Scalar D5GeneralCubicRepr
open D5NormCoeffExact

variable {K S:Type*}[Field K][Field S][Infinite K]

/-- One scalar over the original infinite field avoids every bad root
    even when the norm polynomials are only expressed over the extension. -/
theorem common_scalar (i:K→+*S)(A:S)(a b:Fin 3→S)(hA:A≠0)(h2:(2:S)≠0):
    ∃ t:K,∀ j:Fin 3,(normPoly A (a j) (b j)).eval (i t)≠0:=by
  classical
  let P:=∏ j:Fin 3,normPoly A (a j) (b j)
  have hp:P≠0:=Finset.prod_ne_zero_iff.mpr (fun j hj=>normPoly_nonzero A (a j) (b j) hA h2)
  have hfinite:Set.Finite {x:K | IsRoot P (i x)}:=
    Set.Finite.preimage i.injective.injOn (finite_setOfPred_isRoot hp)
  obtain ⟨t,ht⟩:=hfinite.exists_notMem
  have hP:P.eval (i t)≠0:=ht
  refine ⟨t,fun j hj=>hP ?_⟩
  unfold P
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

variable {F:Type*}[Field F][Infinite F]

/-- Actual Hilbert90 in the full original six-dimensional étale algebra.
    All three cubic factors use the same original scalar t, and the
    resulting δ lies in the original quotient, not in its splitting field. -/
theorem actual_hilbert90_cubic (d A:F)(hd:d≠0)(hA:A≠0)(h2:(2:F)≠0)(h3:(3:F)≠0)
    (u:QuadraticAlgebra (AdjoinRoot (cubicP d)) (-(AdjoinRoot.of (cubicP d) A)) 0)
    (hu:u.re^2+AdjoinRoot.of (cubicP d) A*u.im^2=1):
    ∃ δ:QuadraticAlgebra (AdjoinRoot (cubicP d)) (-(AdjoinRoot.of (cubicP d) A)) 0,
      IsUnit δ ∧ δ=u*star δ:=by
  let B:=AdjoinRoot (cubicP d)
  let of:=AdjoinRoot.of (cubicP d)
  let S:=AlgebraicClosure F
  let i:F→+*S:=algebraMap F S
  obtain ⟨r0,r1,r2,hr⟩:=cubic_repr d u.re
  obtain ⟨s0,s1,s2,hs⟩:=cubic_repr d u.im
  let r:Tri F:=⟨r0,r1,r2⟩
  let s:Tri F:=⟨s0,s1,s2⟩
  have hr':mkTri d r=u.re:=hr.symm
  have hs':mkTri d s=u.im:=hs.symm
  have hD:i d≠0:=(_root_.map_ne_zero i).2 hd
  have hA':i A≠0:=(_root_.map_ne_zero i).2 hA
  have h2':(2:S)≠0:=by simpa only [map_ofNat] using (_root_.map_ne_zero i).2 h2
  have h3':(3:S)≠0:=by simpa only [map_ofNat] using (_root_.map_ne_zero i).2 h3
  obtain ⟨root,hinj,hcubic⟩:=cubic_split_roots (i d) hD h3'
  let a:Fin 3→S:=fun j=>atRoot (mapTri i r) (root j)
  let b:Fin 3→S:=fun j=>atRoot (mapTri i s) (root j)
  obtain ⟨t,ht⟩:=common_scalar i (i A) a b hA' h2'
  let D:=add (add (scale 2 (add one r)) (scale (4*A*t) s)) (scale (2*A*t^2) (sub one r))
  have hv (j:Fin 3):atRoot (mapTri i D) (root j)≠0:=by
    have H:atRoot (mapTri i D) (root j)=(normPoly (i A) (a j) (b j)).eval (i t):=by
      simp only [D,D5CayleyEval.map_add,D5CayleyEval.map_sub,map_scale,map_one_tri,map_ofNat,_root_.map_mul,map_pow,
        D5TriRootEval.eval_add,D5TriRootEval.eval_sub,D5TriRootEval.eval_scale,D5TriRootEval.eval_one,normPoly_eval,a,b]
      ring
    rw [H]
    exact ht j
  have hN:D5CayleyDegree.norm (i d) (mapTri i D)≠0:=norm_nonzero_of_evals (i d) root hinj hcubic _ hv
  have hN0:D5CayleyDegree.norm d D≠0:=by
    intro h
    apply hN
    rw [←map_norm,h,_root_.map_zero]
  have hDu:IsUnit (mkTri d D):=D5CubicAdjActual.quad_unit _ _ _ _ (isUnit_iff_ne_zero.mpr hN0)
  let δ:=candidate (of A) u (of t)
  have Hnorm:QuadraticAlgebra.norm δ=mkTri d D:=by
    rw [candidate_norm _ _ _ hu]
    unfold D
    simp only [mk_add,mk_sub,mk_scale,mk_one,hr',hs',_root_.map_mul,map_pow,map_ofNat]
    ring
  have Hprod:IsUnit (δ*star δ):=by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,Hnorm]
    exact hDu.map (algebraMap B _)
  exact ⟨δ,isUnit_of_mul_isUnit_left Hprod,candidate_relation _ _ _ hu⟩

#print axioms common_scalar
#print axioms actual_hilbert90_cubic
end D5Hilbert90Cubic
