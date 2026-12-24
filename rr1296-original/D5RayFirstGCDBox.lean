import D5RayFirstBadAxis
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace D5RayFirstGCDBox
open D5RayMove
variable {R:Type*}[CommRing R]

/-- First move after extracting actual common factor g of u and v.
    Integral formula remains integral for every center. -/
def Yscaled (U V x y w l z a b:R):Fin 5→R:=
  let D:=U*a^2+V*b^2
  let J:=U*(x-y)*a+V*(w-l)*b
  ![D*x-J*a,D*y+J*a,D*w-J*b,D*l+J*b,D*z]

theorem common_factor {K:Type*}[Field K](g U V x y w l z a b:K)(hu:x+y=g*U)(hv:w+l=g*V):
    firstQ x y w l z a b=fun i=>g*Yscaled U V x y w l z a b i:=by
  funext i
  fin_cases i <;> simp [firstQ,firstD,firstJ,Yscaled,hu,hv] <;> ring

variable {K:Type*}[Field K]

/-- Degenerate residual first-box pattern with primitive original
    tuple and both original pair sums zero. Its p=q≠0 follows
    without assumptions on the common extracted factor. -/
theorem residual_pattern (x y w l z:K)
    (hu:x+y=0)(hv:w+l=0)(hxl:x+l=0)(hyw:y+w=0)(hz:z=0)
    (hprim:x≠0∨y≠0∨w≠0∨l≠0∨z≠0)(h2:(2:K)≠0):
    x-y=w-l ∧ x-y≠0:=by
  have H:x-y=w-l:=by linear_combination hxl-hyw
  refine ⟨H,?_⟩
  intro E
  have hx:2*x=0:=by linear_combination hu+E
  have hx0:x=0:=(mul_eq_zero.mp hx).resolve_left h2
  have hy:y=0:=by linear_combination hu-hx0
  have hw:w=0:=by linear_combination hyw-hy
  have hl:l=0:=by linear_combination hxl-hx0
  exact hprim.elim (fun h=>h hx0) (fun h=>h.elim (fun H=>H hy) (fun H=>H.elim (fun H=>H hw) (fun H=>H.elim (fun H=>H hl) (fun H=>H hz))))

/-- Actual Y/g after a=b=1 has both crossed sums units. -/
theorem scaled_residual (U V x y w l z:K)
    (hxl:x+l=0)(hyw:y+w=0)(hs:U+V≠0)(hP:x-y≠0):
    let Y:=Yscaled U V x y w l z 1 1
    Y 0+Y 2= -(x-y)*(U+V) ∧
      Y 1+Y 3=(x-y)*(U+V) ∧ (Y 0+Y 2≠0) ∧ (Y 1+Y 3≠0):=by
  let Y:=Yscaled U V x y w l z 1 1
  have H1:Y 0+Y 2= -(x-y)*(U+V):=by
    simp [Y,Yscaled]
    linear_combination (U-V)*hyw+2*V*hxl
  have H2:Y 1+Y 3=(x-y)*(U+V):=by
    simp [Y,Yscaled]
    linear_combination (U-V)*hxl+2*V*hyw
  exact ⟨H1,H2,H1 ▸ mul_ne_zero (neg_ne_zero.mpr hP) hs,H2 ▸ mul_ne_zero hP hs⟩
#print axioms common_factor
#print axioms residual_pattern
#print axioms scaled_residual
end D5RayFirstGCDBox
