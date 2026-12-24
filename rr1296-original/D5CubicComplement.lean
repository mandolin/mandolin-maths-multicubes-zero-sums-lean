import D5CubicLinearSplit
namespace D5CubicComplement
open Polynomial D5CubicLinearSplit
variable {R:Type*}[CommRing R]

/-- The actual linear AdjoinRoot is its original base ring. -/
noncomputable def linearEval (α:R):AdjoinRoot (lin α)→+*R:=
  AdjoinRoot.lift (RingHom.id R) α (by simp [lin])

noncomputable def linearEquiv (α:R):AdjoinRoot (lin α)≃+*R where
  __:=linearEval α
  invFun:=AdjoinRoot.of (lin α)
  left_inv a:=by
    obtain ⟨f,rfl⟩:=AdjoinRoot.mk_surjective a
    change AdjoinRoot.of (lin α) (linearEval α (AdjoinRoot.mk (lin α) f))=AdjoinRoot.mk (lin α) f
    rw [linearEval,AdjoinRoot.lift_mk,Polynomial.eval₂_id,←AdjoinRoot.mk_C]
    symm
    rw [AdjoinRoot.mk_eq_mk]
    exact X_sub_C_dvd_sub_C_eval
  right_inv a:=by simp [linearEval,AdjoinRoot.lift_of]

theorem linearEquiv_mk (α:R)(f:Polynomial R):
    linearEquiv α (AdjoinRoot.mk (lin α) f)=f.eval α:=by
  change linearEval α (AdjoinRoot.mk (lin α) f)=_
  rw [linearEval,AdjoinRoot.lift_mk,Polynomial.eval₂_id]

/-- If Z≡α at the one bad root, the quadratic complement still has
    invertible Z−θ whenever its actual scalar Q(Z) is a unit. -/
theorem complement_linear_unit (α Z:R)(hu:IsUnit (Z^2+α*Z+α^2)):
    IsUnit (AdjoinRoot.of (compQ α) Z-AdjoinRoot.root (compQ α)):=by
  let of:=AdjoinRoot.of (compQ α)
  let theta:=AdjoinRoot.root (compQ α)
  have H:=AdjoinRoot.eval₂_root (compQ α)
  have Hθ:theta^2+of α*theta+(of α)^2=0:=by
    change (X^2+C α*X+C (α^2)).eval₂ of theta=0 at H
    simpa only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,map_pow] using H
  have Hprod:(of Z-theta)*(of Z+theta+of α)=of (Z^2+α*Z+α^2):=by
    simp only [map_add,map_mul,map_pow]
    linear_combination -Hθ
  have Hunit:IsUnit ((of Z-theta)*(of Z+theta+of α)):=by rw [Hprod];exact hu.map of
  exact isUnit_of_mul_isUnit_left Hunit

/-- The original Z³−d identity has the exact bad linear factor and
    unit quadratic cofactor, yielding the same valuation without
    arbitrary scaling. -/
theorem original_bad_factor (d α Z:R)(hα:α^3=d):
    Z^3-d=(Z-α)*(Z^2+α*Z+α^2):=by rw [←hα];ring

#print axioms linearEquiv_mk
#print axioms complement_linear_unit
#print axioms original_bad_factor
end D5CubicComplement
