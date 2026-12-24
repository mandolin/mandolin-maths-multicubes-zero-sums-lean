import D5RayMoveOther
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace D5RayInvolutions
open D5RayMove
variable {K:Type*}[Field K]
theorem first_involutive_raw (x y w l z a b:K):
    let Y:=firstQ x y w l z a b
    let D:=firstD x y w l a b
    firstQ (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) a b=fun i=>D^3*(![x,y,w,l,z]:Fin 5→K) i:=by
  funext i
  fin_cases i <;> simp [firstQ,firstD,firstJ] <;> ring

theorem first_homogeneous (x y w l z a b r:K):
    firstQ (r*x) (r*y) (r*w) (r*l) (r*z) a b=fun i=>r^2*firstQ x y w l z a b i:=by
  funext i
  fin_cases i <;> simp [firstQ,firstD,firstJ] <;> ring

theorem first_inverse_normalized (x y w l z a b d:K)(Q:Fin 5→K)
    (hd:d≠0)(hQ:∀ i,firstQ x y w l z a b i=d*Q i):
    firstQ (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) a b=
      fun i=>(firstD x y w l a b)^3/d^2*(![x,y,w,l,z]:Fin 5→K) i:=by
  have H:=first_involutive_raw x y w l z a b
  dsimp at H
  rw [hQ,hQ,hQ,hQ,hQ,first_homogeneous] at H
  funext i
  have E:=congrFun H i
  change d^2*firstQ (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) a b i=_ at E
  field_simp
  linear_combination E
#print axioms first_involutive_raw
#print axioms first_homogeneous
#print axioms first_inverse_normalized
end D5RayInvolutions
