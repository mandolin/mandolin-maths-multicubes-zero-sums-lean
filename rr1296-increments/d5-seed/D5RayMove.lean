import D5ActualLocalRay
import Mathlib.Data.Fin.VecNotation
namespace D5RayMove
variable {K:Type*}[Field K]

/-- All ingredients are from one fixed P0 and first center. -/
def firstD (x y w l a b:K):K := (x+y)*a^2+(w+l)*b^2
def firstJ (x y w l a b:K):K := (x+y)*(x-y)*a+(w+l)*(w-l)*b
def firstQ (x y w l z a b:K):Fin 5→K :=
  let D:=firstD x y w l a b
  let J:=firstJ x y w l a b
  ![D*x-J*a,D*y+J*a,D*w-J*b,D*l+J*b,D*z]

theorem first_pair_sum (x y w l z a b:K) :
    let Q:=firstQ x y w l z a b
    Q 0+Q 2+ (Q 1+Q 3) = firstD x y w l a b*(x+y+w+l) := by
  simp [firstQ]
  ring

theorem first_actual_B (x y w l z a b:K) :
    let Q:=firstQ x y w l z a b
    Q 0+Q 2=(x+y)*(y+w)*a^2-((x+y)*(x-y)+(w+l)*(w-l))*a*b+
      (w+l)*(x+l)*b^2 := by
  simp [firstQ,firstD,firstJ]
  ring

theorem first_D_zero_units (u v p q a b:K)
    (hu:u≠0)(hv:v≠0)(hs:u+v≠0)(hK:u*p^2+v*q^2≠0)
    (hpair:a≠0 ∨ b≠0)(hD:u*a^2+v*b^2=0):
    a≠0 ∧ b≠0 ∧ a+b≠0 ∧ a-b≠0 ∧ u*p*a+v*q*b≠0:=by
  have ha:a≠0:=by
    intro ha
    rw [ha,zero_pow (by decide:2≠0),mul_zero,zero_add] at hD
    exact hpair.elim (fun H=>H ha) (fun H=>mul_ne_zero hv (pow_ne_zero _ H) hD)
  have hb:b≠0:=by
    intro hb
    rw [hb,zero_pow (by decide:2≠0),mul_zero,add_zero] at hD
    exact mul_ne_zero hu (pow_ne_zero _ ha) hD
  refine ⟨ha,hb,?_,?_,?_⟩
  · intro h
    have H:(u+v)*a^2=0:=by
      linear_combination hD+v*(a-b)*h
    exact mul_ne_zero hs (pow_ne_zero _ ha) H
  · intro h
    have H:(u+v)*a^2=0:=by
      linear_combination hD+v*(a+b)*h
    exact mul_ne_zero hs (pow_ne_zero _ ha) H
  · intro h
    have H:u*a^2*(u*p^2+v*q^2)=0:=by
      linear_combination v*q^2*hD+(u*p*a-v*q*b)*h
    exact mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ ha)) hK H

theorem first_B_zero_ratio (x y w l z a b:K)
    (hD:firstD x y w l a b≠0)(hs:x+y+w+l≠0)
    (hB:firstQ x y w l z a b 0+firstQ x y w l z a b 2=0):
    let Q:=firstQ x y w l z a b
    Q 1+Q 3≠0 ∧ Q 4/(Q 1+Q 3)=z/(x+y+w+l) := by
  have H:=first_pair_sum x y w l z a b
  dsimp at H ⊢
  rw [hB,zero_add] at H
  refine ⟨H ▸ mul_ne_zero hD hs,?_⟩
  rw [H]
  simp only [firstQ,Matrix.cons_val_zero,Matrix.cons_val_succ]
  change firstD x y w l a b*z/(firstD x y w l a b*(x+y+w+l))=_
  rw [mul_div_mul_left _ _ hD]

/-- Actual divided second move, in original ordering. -/
def secondW {R:Type*}[CommRing R](Q:Fin 5→R)(a k:R):Fin 5→R :=
  let B:=Q 0+Q 2
  let v:=Q 1+Q 4
  let D:=a^2+v*B*k^2
  let J:=(Q 0-Q 2)*a+v*(Q 1-Q 4)*k
  let b:=B*k
  ![D*Q 0-J*a,D*Q 1-J*b,D*Q 2+J*a,D*Q 3,D*Q 4+J*b]

theorem second_actual_UV {R:Type*}[CommRing R](Q:Fin 5→R)(a k:R):
    let B:=Q 0+Q 2
    let v:=Q 1+Q 4
    let W:=secondW Q a k
    W 0+W 2=B*(a^2+v*B*k^2) ∧
    W 1+W 3=(Q 1+Q 3)*a^2-B*(Q 0-Q 2)*a*k+v*(Q 4+Q 3)*B*k^2:=by
  simp [secondW]
  constructor <;> ring

/-- Holds over ZMod(p^e), not solely the residue field. -/
theorem second_D_zero_actual {R:Type*}[CommRing R](Q:Fin 5→R)(a k:R)
    (hD:a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2=0):
    let rho:=-((Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*k)
    let W:=secondW Q a k
    W 1-W 3=W 1+W 3 ∧ W 4=-(W 1+W 3) ∧ W 0-W 2=2*rho*a :=by
  simp [secondW,hD] <;> ring

#print axioms first_pair_sum
#print axioms first_actual_B
#print axioms first_D_zero_units
#print axioms first_B_zero_ratio
#print axioms second_actual_UV
#print axioms second_D_zero_actual
end D5RayMove
