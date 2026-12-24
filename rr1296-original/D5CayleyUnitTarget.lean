import D5CayleyGlue
namespace D5CayleyUnitTarget
open Polynomial D5CayleyDegree D5TriRootEval D5CayleyGlue D5SplitPhase
variable {K:Type*}[Field K][Infinite K]

/-- Pick a common scalar ell over an infinite splitting field, avoiding
    all denominator/Delta factors AND the three old plus ratio exclusions. -/
theorem infinite_l_choice (d Z:K)(root:Fin 3→K)(hroot:∀ i,root i≠0)(old:Fin 3→K):
    ∃ l:K,l≠0 ∧ 1+d^2*l^3≠0 ∧ Z*d*l^2-1≠0 ∧
      ∀ i,1+l*(root i)^2+old i≠0:=by
  classical
  let q:Fin 3→Polynomial K:=fun i=> C (1+old i)+C ((root i)^2)*X
  let P:Polynomial K:=X*(1+C (d^2)*X^3)*(C (Z*d)*X^2-1)*(∏ i,q i)
  have hP:P≠0:=by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero ?_) ?_) ?_
    · intro h
      have H:=congrArg (fun q:Polynomial K=>q.coeff 0) h
      simp [coeff_add,coeff_C_mul,coeff_X_pow] at H
    · intro h
      have H:=congrArg (fun q:Polynomial K=>q.coeff 0) h
      simp [coeff_sub,coeff_C_mul,coeff_X_pow] at H
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      intro h
      have H:=congrArg (fun p:Polynomial K=>p.coeff 1) h
      simp only [q,coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_zero,show (1:ℕ)≠0 by decide,if_false,if_true,mul_one,zero_add] at H
      exact pow_ne_zero _ (hroot i) H
  obtain ⟨l,hl⟩:=exists_eval_ne_zero_of_natDegree_lt_card P hP
    (lt_of_lt_of_le Cardinal.natCast_lt_aleph0 (Cardinal.aleph0_le_mk K))
  simp only [P,Polynomial.eval_mul,eval_X,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,eval_C,eval_pow,mul_ne_zero_iff] at hl
  refine ⟨l,hl.1.1.1,hl.1.1.2,hl.1.2,?_⟩
  intro i
  have Hp: (∏ i,q i).eval l≠0:=hl.2
  rw [Polynomial.eval_prod] at Hp
  have Hq: (q i).eval l≠0:=Finset.prod_ne_zero_iff.mp Hp i (Finset.mem_univ _)
  simp only [q,Polynomial.eval_add,Polynomial.eval_mul,eval_C,eval_X] at Hq
  convert Hq using 1 <;> ring

/-- The explicit beta-unit target pair in the same split cubic quotient.
    Its norm, Delta and avoidance of old plus ratio all hold together. -/
theorem unit_beta_good (d A c Z j:K)(root:Fin 3→K)(hinj:Function.Injective root)
    (hcub:∀ i,(root i)^3=d)(hd:d≠0)(h2:(2:K)≠0)(hj:j^2= -A)(hj0:j≠0)(hc:c≠0)
    (hZ:Z^3-d≠0)(r s:Tri K)
    (hn:∀ i,atRoot r (root i)^2+A*atRoot s (root i)^2=c*(Z-root i)):
    ∃ L:Tri K,bad d A r s L≠0:=by
  have hroot:∀ i,root i≠0:=by intro i H;have H' := hcub i;rw [H,zero_pow (by decide:3≠0)] at H';exact hd H'.symm
  let old:Fin 3→K:=fun i=>atRoot r (root i)+j*atRoot s (root i)
  obtain ⟨l,hl,hD,hL,havoid⟩:=infinite_l_choice d Z root hroot old
  let D:=1+d^2*l^3
  let x:=c*(Z+d*l)/D
  let y:=c*(Z*d*l^2-1)/D
  let z:=c*(-Z*l-d*l^2)/D
  let plus:Tri K:=⟨1,0,l⟩
  let minus:Tri K:=⟨x,y,z⟩
  let r':Tri K:=⟨(1+x)/2,y/2,(l+z)/2⟩
  let s':Tri K:=⟨(1-x)/(2*j),-y/(2*j),(l-z)/(2*j)⟩
  have hD':D≠0:=hD
  have hPM:mul d plus minus=⟨c*Z,-c,0⟩:=by
    simp only [plus,minus,mul,Tri.mk.injEq,one_mul,zero_mul,zero_add,add_zero]
    constructor
    · dsimp [x,y,z,D];field_simp;ring
    constructor <;> dsimp [x,y,z,D] <;> field_simp <;> ring
  have hPM' (i:Fin 3):atRoot plus (root i)*atRoot minus (root i)=c*(Z-root i):=by
    rw [←eval_mul d _ _ _ (hcub i),hPM]
    simp [atRoot]
    ring
  have hp' (i:Fin 3):atRoot r' (root i)+j*atRoot s' (root i)=atRoot plus (root i):=by
    simp only [r',s',atRoot,plus,zero_mul,zero_add,add_zero]
    field_simp
    ring
  have hm' (i:Fin 3):atRoot r' (root i)-j*atRoot s' (root i)=atRoot minus (root i):=by
    simp only [r',s',atRoot,minus]
    field_simp
    ring
  have hnorm' (i:Fin 3):atRoot r' (root i)^2+A*atRoot s' (root i)^2=c*(Z-root i):=by
    have H:(atRoot r' (root i)+j*atRoot s' (root i))*(atRoot r' (root i)-j*atRoot s' (root i))=c*(Z-root i):=by rw [hp',hm',hPM']
    linear_combination H+(atRoot s' (root i))^2*hj
  have hy:y≠0:=div_ne_zero (mul_ne_zero hc hL) hD'
  have hdel:delta r' s'≠0:=by
    have H:=split_delta (1:K) j l y z h2 one_ne_zero hj0
    have H':delta r' s'= -(l*y)/(2*j):=by
      simpa only [delta,r',s',mul_one] using H
    rw [H']
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hl hy)) (mul_ne_zero h2 hj0)
  apply actual_cayley_good_from_target d A j root hinj hcub h2 hj hj0 r s r' s' hdel
  intro i
  right
  refine ⟨(hn i).trans (hnorm' i).symm,?_,?_⟩
  · rw [hn]
    apply mul_ne_zero hc
    apply sub_ne_zero.mpr
    intro H
    exact hZ (by rw [H,hcub i,sub_self])
  · rw [hp']
    have H:=havoid i
    change 1+l*(root i)^2+old i≠0 at H
    simpa only [plus,atRoot,zero_mul,add_zero,old] using H

#print axioms infinite_l_choice
#print axioms unit_beta_good
end D5CayleyUnitTarget
