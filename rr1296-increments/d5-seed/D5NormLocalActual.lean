import D5RayMoveOther
namespace D5NormLocalActual
open D5ActualLocalRay
variable {K:Type*}[Field K]

def C5 (x y w l z:K):K:=x^3+y^3+w^3+l^3+z^3

/-- Real outer W original order: U=W1+W3, V=W2+W4. -/
theorem actual_norm_conic (x y w l z:K)(h:C5 x y w l z=0)(h3:(3:K)≠0)(h4:(4:K)≠0):
    let U:=x+w
    let V:=y+l
    let X:=x-w
    let Y:=y-l
    let d:= -(U^3+V^3)/4
    V*Y^2+U*X^2=(-4/3)*(z^3-d) := by
  dsimp
  unfold C5 at h
  field_simp
  linear_combination 4*h

/-- Exact norm of beta=cV(Z-theta), d=theta³.
    This is the actual cubic norm identity from multiplication matrix formula. -/
theorem beta_norm_exact (c V Z d:K):
    cubicNorm d (c*V*Z) (-c*V) 0=c^3*V^3*(Z^3-d):=by
  unfold cubicNorm
  ring

/-- The target's total norm is already a quadratic norm. No need
    to choose a new target's H. -/
theorem same_W_total_norm (U V X Y Z d c:K)
    (h:V*Y^2+U*X^2=c*(Z^3-d)):
    cubicNorm d (c*V*Z) (-c*V) 0 =
      (c*V)^2*((V*Y)^2+U*V*X^2) := by
  rw [beta_norm_exact]
  linear_combination -c^2*V^3*h

/-- Swapping the two pairs preserves the normalized norm equation.
    Actual transformation uses r' =1/r and z'=z/r, x'=y/r,y'=x/r. -/
theorem swapped_normalized_conic (r x y z c:K)(hr:r≠0)
    (h:y^2+r*x^2=c*(z^3+(r^3+1)/4)):
    (x/r)^2+(1/r)*(y/r)^2=c*((z/r)^3+((1/r)^3+1)/4) := by
  field_simp at h ⊢
  linear_combination h

/-- Original fivetest negative-z ratio identity, before Hensel lifting. -/
theorem cubic_ratio_square (Z t d:K) (ht:t^3=d)(hZ:Z≠0)
    (hden:1-d/Z^3≠0):
    (Z-t)/(Z^3-d)=(1-t/Z)/(Z^2*(1-d/Z^3)):=by
  have H:Z^3-d=Z^3*(1-d/Z^3):=by
    field_simp
  rw [H]
  field_simp

#print axioms actual_norm_conic
#print axioms beta_norm_exact
#print axioms same_W_total_norm
#print axioms swapped_normalized_conic
#print axioms cubic_ratio_square
end D5NormLocalActual
