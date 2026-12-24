import RR1296D4B2ActualNineInterpolationSupply
import RR1296D4B2ActualProjGuardUnit
import Mathlib.RingTheory.Coprime.Lemmas
namespace RR1296D4B2ActualProjectionCoprimeNine
open Polynomial RR1296D4B2ActualNineInterpolationSupply RR1296D4B2ActualNineGeometryProjection
set_option maxHeartbeats 800000
lemma coprime_linear_of_eval {K:Type*}[Field K](R:K[X])(x:K)(hx:R.eval x≠0):
 IsCoprime R (X-C x):=by
 have HD:=modByMonic_add_div R (X-C x)
 rw [modByMonic_X_sub_C_eq_C_eval] at HD
 refine ⟨C (R.eval x)⁻¹,-C (R.eval x)⁻¹*(R/ₘ(X-C x)),?_⟩
 calc
  _=C (R.eval x)⁻¹*C (R.eval x):=by linear_combination -(C (R.eval x)⁻¹)*HD
  _=1:=by rw [←map_mul,inv_mul_cancel₀ hx,map_one]
lemma coprime_nine_of_eval {K:Type*}[Field K](R D:K[X])(hD:D.Monic)(hD9:D.natDegree=9)(x:Fin 9→K)(hx:Function.Injective x)
 (hDr:∀i,D.eval (x i)=0)(hR:∀i,R.eval (x i)≠0):IsCoprime R D:=by
 obtain ⟨hm,hn,_,_,hd,_⟩:=actual_nine_interpolation x (fun _=>0) hx
 have H:=monic_nine_match (nineD x) D hm hD hn hD9.le x hx hd hDr
 rw [H,nineD,Lagrange.nodal]
 apply IsCoprime.prod_right
 intro j _
 exact coprime_linear_of_eval R (x j) (hR j)
#print axioms coprime_nine_of_eval
end RR1296D4B2ActualProjectionCoprimeNine
