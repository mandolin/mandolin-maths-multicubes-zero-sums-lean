import D5CayleyUnitTarget
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace D5CayleyUnitNonzero
open D5CayleyDegree D5CayleyEval D5TriRootEval D5CayleyUnitTarget
variable {K:Type*}[Field K]

/-- Actual cubic roots in the algebraic closure, with no repeated roots. -/
theorem cubic_split_roots {K:Type*}[Field K][IsAlgClosed K](d:K)(hd:d≠0)(h3:(3:K)≠0):
    ∃ root:Fin 3→K,Function.Injective root ∧ ∀ i,(root i)^3=d:=by
  classical
  let P:=D5ResidueCubic.cub d
  have hm:P.Monic:=Polynomial.monic_X_pow_sub_C d (by decide)
  have hP:P≠0:=hm.ne_zero
  have hdeg:P.natDegree=3:=by unfold P D5ResidueCubic.cub;compute_degree!
  have hsep:P.Separable:=D5ResidueCubic.cub_separable d hd h3
  let S:=P.roots.toFinset
  have hcard:S.card=3:=by
    unfold S
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),IsAlgClosed.card_roots_eq_natDegree,hdeg]
  let E:S≃Fin 3:=Fintype.equivFinOfCardEq (by simpa using hcard)
  let root:Fin 3→K:=fun i=>(E.symm i:S)
  have hI:Function.Injective root:=Subtype.val_injective.comp E.symm.injective
  refine ⟨root,hI,?_⟩
  intro i
  have hi:(root i)∈P.roots:=Multiset.mem_toFinset.mp (E.symm i).property
  have H:Polynomial.IsRoot P (root i):=(Polynomial.mem_roots hP).1 hi
  unfold Polynomial.IsRoot P D5ResidueCubic.cub at H
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] at H
  exact H

/-- Polynomial substitution into a field extension evaluates the actual
    bad polynomial as the identical triple formula over that extension. -/
theorem bad_eval_extension {F S:Type*}[Field F][Field S](i:F→+*S)(d A:F)(r s:Tri F)(L:Tri S):
    let v:Fin 3→S:= ![L.r,L.a,L.e]
    let rP:Tri (MvPolynomial (Fin 3) F):=⟨MvPolynomial.C r.r,MvPolynomial.C r.a,MvPolynomial.C r.e⟩
    let sP:Tri (MvPolynomial (Fin 3) F):=⟨MvPolynomial.C s.r,MvPolynomial.C s.a,MvPolynomial.C s.e⟩
    let LP:Tri (MvPolynomial (Fin 3) F):=⟨MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2⟩
    MvPolynomial.eval₂Hom i v (bad (MvPolynomial.C d) (MvPolynomial.C A) rP sP LP)=
      bad (i d) (i A) (mapTri i r) (mapTri i s) L :=by
  dsimp only
  rw [map_bad (MvPolynomial.eval₂Hom i ![L.r,L.a,L.e])]
  cases r <;> cases s <;> cases L <;>
    simp [mapTri,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X]

/-- Crucial P≠0: any actual beta-unit original norm pair over the field
    gives a nonzero actual degree-18 Cayley certificate. The witness is
    constructed over its algebraic closure, then descended by eval₂. -/
theorem unit_beta_bad_nonzero (d A c Z:K)(r s:Tri K)
    (hd:d≠0)(hA:A≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)(hc:c≠0)(hZ:Z^3-d≠0)
    (hW:add (mul d r r) (scale A (mul d s s))=⟨c*Z,-c,0⟩):
    let rP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.C r.r,MvPolynomial.C r.a,MvPolynomial.C r.e⟩
    let sP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.C s.r,MvPolynomial.C s.a,MvPolynomial.C s.e⟩
    let LP:Tri (MvPolynomial (Fin 3) K):=⟨MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2⟩
    bad (MvPolynomial.C d) (MvPolynomial.C A) rP sP LP≠0:=by
  let S:=AlgebraicClosure K
  let i:K→+*S:=algebraMap K S
  have hD:i d≠0:=(_root_.map_ne_zero i).2 hd
  have hA':i A≠0:=(_root_.map_ne_zero i).2 hA
  have h2':(2:S)≠0:=by simpa only [map_ofNat] using (_root_.map_ne_zero i).2 h2
  have h3':(3:S)≠0:=by simpa only [map_ofNat] using (_root_.map_ne_zero i).2 h3
  have hc':i c≠0:=(_root_.map_ne_zero i).2 hc
  have hz':(i Z)^3-i d≠0:=by simpa only [_root_.map_sub,map_pow] using (_root_.map_ne_zero i).2 hZ
  obtain ⟨root,hinj,hcubic⟩:=cubic_split_roots (i d) hD h3'
  obtain ⟨j,hj⟩:=IsAlgClosed.exists_pow_nat_eq (-(i A)) (n:=2) (by decide)
  have hj0:j≠0:=by intro H;rw [H,zero_pow (by decide:2≠0)] at hj;exact hA' (neg_eq_zero.mp hj.symm)
  have HW:add (mul (i d) (mapTri i r) (mapTri i r)) (scale (i A) (mul (i d) (mapTri i s) (mapTri i s)))=⟨i c*i Z,-i c,0⟩:=by
    have H:=congrArg (mapTri i) hW
    rw [D5CayleyEval.map_add,map_mul_tri,map_scale,map_mul_tri] at H
    simpa only [mapTri,_root_.map_mul,_root_.map_neg,map_zero] using H
  have Hnorm (n:Fin 3):atRoot (mapTri i r) (root n)^2+i A*atRoot (mapTri i s) (root n)^2=
      i c*(i Z-root n):=by
    calc
      _=atRoot (add (mul (i d) (mapTri i r) (mapTri i r)) (scale (i A) (mul (i d) (mapTri i s) (mapTri i s)))) (root n):=by
        simp only [D5TriRootEval.eval_add,D5TriRootEval.eval_scale,D5TriRootEval.eval_mul (i d) _ _ _ (hcubic n),pow_two]
      _=atRoot ⟨i c*i Z,-i c,0⟩ (root n):=congrArg (fun z:Tri S=>atRoot z (root n)) HW
      _=_:=by simp only [atRoot,zero_mul,add_zero];ring
  obtain ⟨L,hL⟩:=unit_beta_good (i d) (i A) (i c) (i Z) j root hinj hcubic hD h2' hj hj0 hc' hz'
    (mapTri i r) (mapTri i s) Hnorm
  dsimp only
  intro h
  have H:=bad_eval_extension i d A r s L
  dsimp only at H
  rw [h,_root_.map_zero] at H
  exact hL H.symm

#print axioms cubic_split_roots
#print axioms bad_eval_extension
#print axioms unit_beta_bad_nonzero
end D5CayleyUnitNonzero
