import D5CubicAdjActual
namespace D5SplitPhase
open Polynomial D5NormCoeffExact D5NormDivisibility D5CubicAdjActual D5QuadraticCubicNorm
variable {K:Type*}[Field K]

/-- The explicit split-phase branch has exactly these denominator and
    Delta factors. This holds even when d=0 (the cubic quotient may
    be non-reduced), so does not presuppose all roots distinct. -/
theorem split_branch_components (d c V Z l:K)
    (hD:1+d^2*l^3≠0):
    let D:=1+d^2*l^3
    let x:=c*V*(Z+d*l)/D
    let y:=c*V*(Z*d*l^2-1)/D
    let z:=c*V*(-Z*l-d*l^2)/D
    AdjoinRoot.mk (cubicP d) (quad 1 0 l)*AdjoinRoot.mk (cubicP d) (quad x y z)=
      AdjoinRoot.of (cubicP d) (c*V)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
    N d 1 0 l=D ∧
    N d x y z=(c*V)^3*(Z^3-d)/D:=by
  let D:=1+d^2*l^3
  let x:=c*V*(Z+d*l)/D
  let y:=c*V*(Z*d*l^2-1)/D
  let z:=c*V*(-Z*l-d*l^2)/D
  have hD':D≠0:=hD
  have h0:1*x+d*(0*z+l*y)=c*V*Z:=by dsimp [x,y,z,D];field_simp;ring
  have h1:1*y+0*x+d*l*z= -(c*V):=by dsimp [x,y,z,D];field_simp;ring
  have h2:1*z+0*y+l*x=0:=by dsimp [x,y,z,D];field_simp;ring
  have Hprod:AdjoinRoot.mk (cubicP d) (quad 1 0 l)*AdjoinRoot.mk (cubicP d) (quad x y z)=
      AdjoinRoot.of (cubicP d) (c*V)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
    rw [quad_mul,h0,h1,h2]
    change AdjoinRoot.mk (cubicP d) (quad _ _ _)=AdjoinRoot.mk (cubicP d) (C _)*(AdjoinRoot.mk (cubicP d) (C _)-AdjoinRoot.mk (cubicP d) X)
    simp only [←map_mul,←map_sub]
    congr 1
    simp only [quad,map_mul,map_neg,map_zero,zero_mul,add_zero]
    ring
  have HN:N d 1 0 l=D:=by unfold N D;ring
  have H:=N_mul d 1 0 l x y z
  rw [h0,h1,h2,HN] at H
  refine ⟨Hprod,HN,?_⟩
  apply (eq_div_iff hD').2
  unfold N at H ⊢
  linear_combination H

/-- The physical f/g coefficient transform gives a nonzero Delta
    exactly when l and the actual linear minus coefficient are nonzero. -/
theorem split_delta (V j l y z:K)(h2:(2:K)≠0)(hV:V≠0)(hj:j≠0):
    let a:=y/(2*V)
    let e:=(l+z)/(2*V)
    let b:= -y/(2*j)
    let s:=(l-z)/(2*j)
    e*b-s*a= -(l*y)/(2*V*j) :=by
  dsimp
  field_simp
  ring

/-- At most six forbidden scalar residues in this explicit branch,
    not merely an unspecified bounded bad set. -/
theorem split_l_choice [Fintype K] (d Z:K)(hcard:6<Fintype.card K):
    ∃ l:K,l≠0 ∧ 1+d^2*l^3≠0 ∧ Z*d*l^2-1≠0:=by
  let P:Polynomial K:=X*(1+C (d^2)*X^3)*(C (Z*d)*X^2-1)
  have hP:P≠0:=by
    apply mul_ne_zero (mul_ne_zero X_ne_zero ?_) ?_
    · intro h
      have H:=congrArg (fun q:Polynomial K=>q.coeff 0) h
      simp [coeff_add,coeff_C_mul,coeff_X_pow] at H
    · intro h
      have H:=congrArg (fun q:Polynomial K=>q.coeff 0) h
      simp [coeff_sub,coeff_C_mul,coeff_X_pow] at H
  have hd:P.natDegree≤6:=by unfold P;compute_degree!
  obtain ⟨l,hl⟩:=exists_eval_ne_zero_of_natDegree_lt_card P hP
    (by rw [Cardinal.mk_fintype]; exact_mod_cast lt_of_le_of_lt hd hcard)
  simp only [P,eval_mul,eval_X,eval_add,eval_sub,eval_one,eval_C,eval_pow,mul_ne_zero_iff] at hl
  exact ⟨l,hl.1.1,hl.1.2,hl.2⟩

#print axioms split_l_choice
#print axioms split_branch_components
#print axioms split_delta
end D5SplitPhase
