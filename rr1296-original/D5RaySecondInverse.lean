import D5RayInvolutions
import D5RaySecondModified
namespace D5RaySecondInverse
open D5RayMove D5RaySecondModified
variable {K:Type*}[Field K]
def D2 (Q:Fin 5→K)(a b:K):K:=(Q 0+Q 2)*a^2+(Q 1+Q 4)*b^2
def J2 (Q:Fin 5→K)(a b:K):K:=(Q 0+Q 2)*(Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*b
def secondRaw (Q:Fin 5→K)(a b:K):Fin 5→K:=
 let D:=D2 Q a b
 let J:=J2 Q a b
 ![D*Q 0-J*a,D*Q 1-J*b,D*Q 2+J*a,D*Q 3,D*Q 4+J*b]

theorem second_raw_involution (Q:Fin 5→K)(a b:K):
    secondRaw (secondRaw Q a b) a b=fun i=>(D2 Q a b)^3*Q i:=by
  funext i
  fin_cases i <;> simp [secondRaw,D2,J2] <;> ring

theorem second_raw_homogeneous (Q:Fin 5→K)(a b r:K):
    secondRaw (fun i=>r*Q i) a b=fun i=>r^2*secondRaw Q a b i:=by
  funext i
  fin_cases i <;> simp [secondRaw,D2,J2] <;> ring

theorem second_actual_inverse (Q W:Fin 5→K)(a k d:K)(hd:d≠0)
    (hB:Q 0+Q 2≠0)(hW:∀ i,secondW Q a k i=d*W i):
    let b:=(Q 0+Q 2)*k
    secondRaw W a b=fun i=>(D2 Q a b)^3/((Q 0+Q 2)*d)^2*Q i:=by
  let b:=(Q 0+Q 2)*k
  let r:=(Q 0+Q 2)*d
  have hR:r≠0:=mul_ne_zero hB hd
  have EH:secondRaw Q a b=fun i=>r*W i:=by
    have H:=actual_center_divide Q a k hB
    change secondRaw Q a b=fun i=>(Q 0+Q 2)*secondW Q a k i at H
    rw [H]
    funext i
    rw [hW]
    unfold r
    ring
  have H:=second_raw_involution Q a b
  rw [EH,second_raw_homogeneous] at H
  funext i
  have E:=congrFun H i
  change r^2*secondRaw W a b i=(D2 Q a b)^3*Q i at E
  change secondRaw W a b i=(D2 Q a b)^3/r^2*Q i
  field_simp
  linear_combination E
#print axioms second_raw_involution
#print axioms second_raw_homogeneous
#print axioms second_actual_inverse
end D5RaySecondInverse
