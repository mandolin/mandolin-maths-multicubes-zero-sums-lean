import D5RayMoveOther
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace D5RaySecondModified
open D5RayMove
variable {K:Type*}[Field K]

/-- Using b=Bk and dividing the actual move by B before selecting
    primes preserves its discriminant exactly, not just square class. -/
theorem modified_discriminant (Q:Fin 5→K)(hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0):
    let B:=Q 0+Q 2
    let A:=Q 1+Q 3
    let v:=Q 1+Q 4
    let p:=Q 0-Q 2
    let C:=v*(Q 4+Q 3)*B
    3*((-B*p)^2-4*A*C)= -B*(B^3+4*(v+Q 3)^3):=by
  dsimp
  linear_combination 4*(Q 0+Q 2)*hC

theorem actual_center_divide (Q:Fin 5→K)(a k:K)(hB:Q 0+Q 2≠0):
    let B:=Q 0+Q 2
    let v:=Q 1+Q 4
    let p:=Q 0-Q 2
    let q:=Q 1-Q 4
    let b:=B*k
    let D:=B*a^2+v*b^2
    let J:=B*p*a+v*q*b
    ![D*Q 0-J*a,D*Q 1-J*b,D*Q 2+J*a,D*Q 3,D*Q 4+J*b]=
      fun i=>B*secondW Q a k i:=by
  dsimp
  funext i
  fin_cases i <;> simp [secondW] <;> ring

/-- The ray square-class equality uses the actual modified
    discriminant and exact same sigma controlled by G2. -/
theorem square_class_same (Q:Fin 5→K)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0)
    (hB:Q 0+Q 2≠0)(h3:(3:K)≠0)(h4:(4:K)≠0):
    let B:=Q 0+Q 2
    let A:=Q 1+Q 3
    let v:=Q 1+Q 4
    let c:K:= -4/3
    let D:=(-B*(Q 0-Q 2))^2-4*A*(v*(Q 4+Q 3)*B)
    c^3*(((v+Q 3)/B)^3+1/4)= D*(c/B^2)^2:=by
  dsimp
  let B:=Q 0+Q 2
  let S:=Q 1+Q 4+Q 3
  let T:=(-(Q 0+Q 2)*(Q 0-Q 2))^2-4*(Q 1+Q 3)*((Q 1+Q 4)*(Q 4+Q 3)*(Q 0+Q 2))
  have hT:T= -B*(B^3+4*S^3)/3:=by
    apply (eq_div_iff h3).2
    have H:=modified_discriminant Q hC
    dsimp [B,S,T] at *
    linear_combination H
  change (-4/3:K)^3*((S/B)^3+1/4)=T*((-4/3:K)/B^2)^2
  rw [hT]
  have hB0:B≠0:=hB
  field_simp [hB0]
  ring
#print axioms modified_discriminant
#print axioms actual_center_divide
#print axioms square_class_same
end D5RaySecondModified
