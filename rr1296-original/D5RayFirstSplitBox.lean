import D5RaySecondModified
namespace D5RayFirstSplitBox
open D5RayMove
variable {K:Type*}[Field K]

/-- Rational field algebra in first move's special s≡0 box.
    The chosen lambda and lifted delta give the same weighted
    quadratic level exactly. -/
theorem weighted_new_differences (u v p q δ L:K)(hu:u≠0)(hδ:δ≠0)(hL:L≠0)(h2:(2:K)≠0)
    (hδ2:δ^2= -v/u):
    let k:=p^2-δ^2*q^2
    let p':=(L+k/L)/2
    let q':=(L-k/L)/(2*δ)
    u*p'^2+v*q'^2=u*p^2+v*q^2 ∧ p'+δ*q'=L:=by
  dsimp
  have hV:u*δ^2= -v:=by rw [hδ2];field_simp
  constructor
  · field_simp
    linear_combination ((L^2-(p^2-δ^2*q^2))^2-4*δ^2*L^2*q^2)*hV
  · field_simp
    ring

/-- If lambda differs from old p+delta q, the center is nonzero;
    equality of weighted quadratics forces D=2J and D≠0. -/
theorem center_from_differences (u v p q p' q':K)
    (hu:u≠0)(hv:v≠0)(h2:(2:K)≠0)(hK:u*p^2+v*q^2≠0)
    (hneq:p'≠p∨q'≠q)(hEq:u*p'^2+v*q'^2=u*p^2+v*q^2):
    let a:=p-p'
    let b:=q-q'
    let D:=u*a^2+v*b^2
    let J:=u*p*a+v*q*b
    D=2*J ∧ D≠0:=by
  dsimp
  have H:u*(p-p')^2+v*(q-q')^2=2*(u*p*(p-p')+v*q*(q-q')):=by linear_combination hEq
  refine ⟨H,?_⟩
  intro E
  let a:=p-p'
  let b:=q-q'
  have hD:u*a^2+v*b^2=0:=E
  have hJ:u*p*a+v*q*b=0:=by rw [E] at H;exact (mul_eq_zero.mp H.symm).resolve_left h2
  have ha:a≠0:=by
    intro Z
    rw [Z,zero_pow (by decide:2≠0),mul_zero,zero_add] at hD
    have hb:b=0:=by by_contra N;exact pow_ne_zero 2 N ((mul_eq_zero.mp hD).resolve_left hv)
    have h1:p=p':=sub_eq_zero.mp Z
    have h2:q=q':=sub_eq_zero.mp hb
    exact hneq.elim (fun N=>N h1.symm) (fun N=>N h2.symm)
  have H0:u*a^2*(u*p^2+v*q^2)=0:=by
    linear_combination v*q^2*hD+(u*p*a-v*q*b)*hJ
  exact mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ ha)) hK H0

/-- Actual normalized first output differences equal p',q' on the
    same point when D=2J. -/
theorem actual_normalized_differences (x y w l z p' q':K)
    (h2:(2:K)≠0)
    (hD:firstD x y w l (x-y-p') (w-l-q')≠0)
    (hEq:firstD x y w l (x-y-p') (w-l-q')=2*firstJ x y w l (x-y-p') (w-l-q')):
    let Y:=firstQ x y w l z (x-y-p') (w-l-q')
    let D:=firstD x y w l (x-y-p') (w-l-q')
    (Y 0-Y 1)/D=p' ∧ (Y 2-Y 3)/D=q' ∧
    (Y 0+Y 2)/D=((x+y+w+l)+(p'+q'))/2 ∧
    (Y 1+Y 3)/D=((x+y+w+l)-(p'+q'))/2:=by
  dsimp
  simp [firstQ]
  constructor
  · apply (div_eq_iff hD).2
    linear_combination (x-y-p')*hEq
  constructor
  · apply (div_eq_iff hD).2
    linear_combination (w-l-q')*hEq
  constructor
  · apply (div_eq_iff hD).2
    field_simp
    linear_combination (x-y-p'+w-l-q')*hEq
  · apply (div_eq_iff hD).2
    field_simp
    linear_combination -(x-y-p'+w-l-q')*hEq
#print axioms weighted_new_differences
#print axioms center_from_differences
#print axioms actual_normalized_differences
end D5RayFirstSplitBox
