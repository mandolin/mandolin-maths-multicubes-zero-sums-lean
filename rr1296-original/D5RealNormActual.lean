import D5RealCompanion
namespace D5RealNormActual
open Polynomial QuadraticAlgebra D5RealCubicNorm D5RealCompanion D5RealNormPairs D5ActualHasseCRT D5OuterLocalBridge D5ResidueCubic D5SixNormBridge D5NormCoeffExact

theorem real_linear_coprime (α:ℝ)(hα:α≠0):IsCoprime (X-C α) (qcomp α):=by
  let u:ℝ:=(3*α^2)⁻¹
  have hu:u*(3*α^2)=1:=inv_mul_cancel₀ (by positivity)
  refine ⟨-C u*(X+C (2*α)),C u,?_⟩
  have H:(C u:Polynomial ℝ)*(3*(C α)^2)=1:=by
    rw [←map_pow,←map_ofNat C 3,←map_mul,←map_mul,hu,map_one]
  unfold qcomp
  rw [map_mul,map_ofNat,map_pow]
  linear_combination H

theorem real_linear_beta (A C0 Z α h k:ℝ)(hA:A≠0)(hα:α≠0)
    (hH:h^2+A*k^2=C0*(Z^3-α^3))(hn:C0*(Z^3-α^3)≠0):
    ∃ a b:AdjoinRoot (X-C α),a^2+AdjoinRoot.mk (X-C α) (C A)*b^2=
      AdjoinRoot.mk (X-C α) (C C0*(C Z-X)):=by
  have E:AdjoinRoot.root (X-C α)=AdjoinRoot.of (X-C α) α:=by
    have H:=AdjoinRoot.eval₂_root (X-C α)
    rw [eval₂_sub,eval₂_X,eval₂_C] at H
    exact sub_eq_zero.mp H
  have HB:∃ a b:ℝ,a^2+A*b^2=C0*(Z-α):=by
    by_cases hpos:0<A
    · have H:=real_linear_beta_positive A C0 Z α h k hpos hα hH hn
      exact ⟨Real.sqrt (C0*(Z-α)),0,by simp [Real.sq_sqrt H.le]⟩
    · let j:=Real.sqrt (-A)
      have hN:0< -A:=by rcases lt_or_gt_of_ne hA with h|h <;> linarith
      have hj:j^2= -A:=Real.sq_sqrt hN.le
      have hjn:j≠0:=by dsimp [j];positivity
      exact split_scalar_norm A j (C0*(Z-α)) (by norm_num) hj hjn
  obtain ⟨a,b,hab⟩:=HB
  let e:=AdjoinRoot.of (X-C α)
  refine ⟨e a,e b,?_⟩
  rw [map_mul,map_sub,AdjoinRoot.mk_C,AdjoinRoot.mk_C,AdjoinRoot.mk_C]
  rw [show AdjoinRoot.mk (X-C α) X=AdjoinRoot.root (X-C α) from rfl,E]
  simp only [e,←map_pow,←map_mul,←map_add,←map_sub,hab]

/-- The infinite-place actual six-dimensional norm condition holds
    under the original nonzero conic, including split and nonsplit real
    quadratic cases. Uses the actual real root and its companion. -/
theorem real_actual_seed (d A C0 Z h k:ℝ)(hd:d≠0)(hA:A≠0)
    (hH:h^2+A*k^2=C0*(Z^3-d))(hn:C0*(Z^3-d)≠0):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  obtain ⟨α,hα⟩:=real_cube_root d
  have ha:α≠0:=by intro E;rw [E,zero_pow (by decide : (3:ℕ)≠0)] at hα;exact hd hα.symm
  let f:Fin 2→Polynomial ℝ:=![X-C α,qcomp α]
  have hp:∏ i,f i=cub d:=by
    rw [Fin.prod_univ_two]
    change (X-C α)*(qcomp α)=cub d
    unfold cub qcomp
    rw [←hα]
    simp only [map_pow]
    ring
  have hc:Pairwise fun i j=>IsCoprime (f i) (f j):=by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact real_linear_coprime α ha
    · exact (real_linear_coprime α ha).symm
    · exact (hij rfl).elim
  apply norm_CRT d A C0 Z f hp hc
  intro i
  fin_cases i
  · exact real_linear_beta A C0 Z α h k hA ha (hα.symm ▸ hH) (hα.symm ▸ hn)
  · obtain ⟨a,ha'⟩:=companion_beta_square α C0 Z ha
    have HH:∃ aa bb:AdjoinRoot (qcomp α),aa^2+AdjoinRoot.mk (qcomp α) (C A)*bb^2=AdjoinRoot.mk (qcomp α) (C C0*(C Z-X)):=by
      refine ⟨a,0,?_⟩
      rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
      exact ha'
    exact HH

#print axioms real_linear_coprime
#print axioms real_linear_beta
#print axioms real_actual_seed
end D5RealNormActual

