import D5ExactGuardPreserve
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace D5RealNormPairs

/-- Every complex pair has an exact complex square root, with an explicit
    real pair formula. This does not rely on selecting a number field. -/
theorem complex_pair_square (x y:ℝ):∃ a b:ℝ,a^2-b^2=x ∧ 2*a*b=y:=by
  let r:=Real.sqrt (x^2+y^2)
  have ht:0≤x^2+y^2:=by positivity
  have hr:r^2=x^2+y^2:=Real.sq_sqrt ht
  have hr0:0≤r:=Real.sqrt_nonneg _
  have H:0≤r+x:=by
    nlinarith [sq_nonneg y]
  by_cases h:r+x=0
  · have hY:y=0:=by nlinarith
    have hx:x≤0:=by linarith
    refine ⟨0,Real.sqrt (-x),?_,?_⟩
    · rw [zero_pow (by decide : (2:ℕ)≠0),Real.sq_sqrt (by linarith :0≤ -x)]
      ring
    · simp [hY]
  · let a:=Real.sqrt ((r+x)/2)
    have ha:a^2=(r+x)/2:=Real.sq_sqrt (by positivity)
    have ha':a≠0:=by
      intro E
      rw [E,zero_pow (by decide : (2:ℕ)≠0)] at ha
      apply h
      linarith
    let b:=y/(2*a)
    have hb:2*a*b=y:=by dsimp [b];field_simp
    refine ⟨a,b,?_,hb⟩
    have hB:4*a^2*b^2=y^2:=by nlinarith [congrArg (fun v:ℝ=>v^2) hb]
    have h1:4*a^2*(a^2-b^2-x)=0:=by nlinarith [congrArg (fun v:ℝ=>v^2) ha]
    exact (mul_eq_zero.mp h1).resolve_left (by positivity) |> fun H=>by linarith

/-- For a real cubic root, sign of the linear norm component is forced
    by the original total conic, not a new local assumption. -/
theorem real_linear_beta_positive (A C Z α h k:ℝ)(hA:0<A)(hα:α≠0)
    (hH:h^2+A*k^2=C*(Z^3-α^3))(hn:C*(Z^3-α^3)≠0):
    0<C*(Z-α):=by
  have hp:0<C*(Z^3-α^3):=by
    rw [←hH] at hn ⊢
    exact lt_of_le_of_ne (by positivity) (Ne.symm hn)
  have hq:0<Z^2+α*Z+α^2:=by
    nlinarith [sq_pos_of_ne_zero hα,sq_nonneg (2*Z+α)]
  have H:(C*(Z-α))*(Z^2+α*Z+α^2)=C*(Z^3-α^3):=by ring
  rw [←H] at hp
  exact pos_of_mul_pos_left hp (le_of_lt hq)

/-- If -A is square (split quadratic extension), every scalar has
    quadratic norm representation with no additional local condition. -/
theorem split_scalar_norm {K:Type*}[Field K](A j v:K)(h2:(2:K)≠0)(hj:j^2= -A)(hjn:j≠0):
    ∃ a b:K,a^2+A*b^2=v:=by
  refine ⟨(v+1)/2,(v-1)/(2*j),?_⟩
  field_simp
  linear_combination (v-1)^2*hj

#print axioms complex_pair_square
#print axioms real_linear_beta_positive
#print axioms split_scalar_norm
end D5RealNormPairs

