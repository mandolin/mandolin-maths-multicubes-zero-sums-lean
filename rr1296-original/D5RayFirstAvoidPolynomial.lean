import D5RayFirstAvoid
import D5RayFirstSelectedOutside
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Roots
namespace D5RayFirstAvoidPolynomial
noncomputable section
open Polynomial D5RayMove D5RayFirstAvoid D5RayFirstGCDActual D5RayFirstGCDBox

def QP (x y w l z:ℚ):Fin 5→ℚ[X]:=Yscaled (C (x+y)) (C (w+l)) (C x) (C y) (C w) (C l) (C z) 1 X

def DP (x y w l:ℚ):ℚ[X]:=C (x+y)+C (w+l)*X^2
def BP (Q:Fin 5→ℚ[X]):ℚ[X]:=Q 0+Q 2
def AP (Q:Fin 5→ℚ[X]):ℚ[X]:=Q 1+Q 3
def vP (Q:Fin 5→ℚ[X]):ℚ[X]:=Q 1+Q 4
def KP (Q:Fin 5→ℚ[X]):ℚ[X]:=BP Q*(Q 0-Q 2)^2+vP Q*(Q 1-Q 4)^2

theorem eval_QP {K:Type*}[Field K][Algebra ℚ K](x y w l z:ℚ)(t:K):
   (fun i=>eval₂ (algebraMap ℚ K) t (QP x y w l z i))=
     firstQ (algebraMap ℚ K x) (algebraMap ℚ K y) (algebraMap ℚ K w) (algebraMap ℚ K l) (algebraMap ℚ K z) 1 t:=by
  have H:=map_scaled (eval₂RingHom (algebraMap ℚ K) t) (C (x+y)) (C (w+l)) (C x) (C y) (C w) (C l) (C z) 1 X
  let f:=algebraMap ℚ K
  change (fun i=>eval₂ f t (QP x y w l z i))=Yscaled (eval₂ f t (C (x+y))) (eval₂ f t (C (w+l))) (eval₂ f t (C x)) (eval₂ f t (C y)) (eval₂ f t (C w)) (eval₂ f t (C l)) (eval₂ f t (C z)) (eval₂ f t 1) (eval₂ f t X) at H
  simpa only [eval₂_C,eval₂_X,eval₂_one,map_add,eval₂_add,f,Yscaled,firstQ,firstD,firstJ] using H

theorem actual_nonzero_guard (x y w l z:ℚ)
    (hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0):
    let Q:=QP x y w l z
    DP x y w l * BP Q * AP Q * vP Q * KP Q≠0:=by
  let K:=AlgebraicClosure ℚ
  let f:ℚ→+*K:=algebraMap ℚ K
  have H (t:ℚ)(ht:t≠0):f t≠0:=fun h=>ht (f.injective (by simpa using h))
  have hu':f x+f y≠0:=by rw [←map_add];exact H _ hu
  have hv':f w+f l≠0:=by rw [←map_add];exact H _ hv
  have hs':(f x+f y)+(f w+f l)≠0:=by rw [←map_add,←map_add,←map_add];exact H _ hs
  have hK':(f x+f y)*(f x-f y)^2+(f w+f l)*(f w-f l)^2≠0:=by
    rw [←map_add,←map_sub,←map_pow,←map_mul,←map_add,←map_sub,←map_pow,←map_mul,←map_add]
    exact H _ hK
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-(f x+f y)/(f w+f l)) (n:=2) (by decide)
  have hD:firstD (f x) (f y) (f w) (f l) 1 d=0:=by
    simp only [firstD,one_pow,mul_one,hd];rw [mul_comm (f w+f l),div_mul_cancel₀ _ hv'];ring
  obtain ⟨b,_,hB,hA,hv0,hK0⟩:=first_geometric_good (f x) (f y) (f w) (f l) (f z) d hu' hv' hs' hK' (by norm_num) hD
  let Q:=QP x y w l z
  have EQ:=eval_QP (K:=K) x y w l z b
  change (fun i=>eval₂ f b (Q i))=firstQ (f x) (f y) (f w) (f l) (f z) 1 b at EQ
  have HDp:DP x y w l≠0:=by
    intro E
    have E0:=congrArg (eval 0) E
    simp [DP] at E0
    exact hu E0
  have HB:BP Q≠0:=by
    intro E
    have E0:=congrArg (eval₂ f b) E
    simp only [BP,eval₂_add,eval₂_zero] at E0
    exact hB (by rw [←EQ];exact E0)
  have HA:AP Q≠0:=by
    intro E
    have E0:=congrArg (eval₂ f b) E
    simp only [AP,eval₂_add,eval₂_zero] at E0
    exact hA (by rw [←EQ];exact E0)
  have Hv:vP Q≠0:=by
    intro E
    have E0:=congrArg (eval₂ f b) E
    simp only [vP,eval₂_add,eval₂_zero] at E0
    exact hv0 (by rw [←EQ];exact E0)
  have HK:KP Q≠0:=by
    intro E
    have E0:=congrArg (eval₂ f b) E
    simp only [KP,BP,vP,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_zero] at E0
    apply hK0
    unfold secondK
    rw [←EQ]
    exact E0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero HDp HB) HA) Hv) HK
#print axioms actual_nonzero_guard
end
end D5RayFirstAvoidPolynomial
