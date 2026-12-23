import D6GammaFrontFieldZero
import D6GammaFrontRing
namespace AtlasD6GammaFrontUniversal
open Polynomial AtlasD6GammaFrontRing AtlasD6GammaSplitUniversal AtlasD6GammaPure AtlasD6GammaExpression
noncomputable section
variable {K:Type*}[Field K][CharZero K]
def V2 (s:K):K[X][X]:=C (genV s)
lemma V2_ne (s:K):V2 s≠0:=by unfold V2;exact C_ne_zero.mpr (genV_ne s)
def frontGen (s c v0 v1 v2:K)(i:Fin 5):K[X][X][X]:=
 out (C (C (C s))) (C (C X)) X (C (C (C c))) (C X) (C (C (C v0))) (C (C (C v1))) (C (C (C v2))) i
theorem front_gen_remainder (s c v0 v1 v2:K)(i:Fin 5):
 frontGen s c v0 v1 v2 i %ₘ (X^3-C (V2 s))=0:=by
 let A:=K[X][X]
 let F:=AlgebraicClosure (FractionRing A)
 let φ:A→+*F:=(algebraMap (FractionRing A) F).comp (algebraMap A (FractionRing A))
 have hi:Function.Injective φ:=(RingHom.injective (algebraMap (FractionRing A) F)).comp (IsFractionRing.injective A (FractionRing A))
 have hv:φ (V2 s)≠0:=fun h=>V2_ne s (hi (h.trans (map_zero φ).symm))
 have hl:φ X≠0:=fun h=>X_ne_zero (hi (h.trans (map_zero φ).symm))
 let g:A[X]:=X^3-C (V2 s)
 have hg:g.Monic:=monic_X_pow_sub_C _ (by decide:3≠0)
 apply map_injective φ hi
 rw [Polynomial.map_zero,map_modByMonic φ hg]
 have hmap:g.map φ=X^3-C (φ (V2 s)):=by simp [g]
 change (frontGen s c v0 v1 v2 i).map φ %ₘ g.map φ=0
 rw [hmap,modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ (by decide:3≠0))]
 apply divides_cube _ hv
 intro x hx
 let e:A[X]→+*F:=eval₂RingHom φ x
 have he:((frontGen s c v0 v1 v2 i).map φ).eval x=e (frontGen s c v0 v1 v2 i):=by simp [e,Polynomial.eval_map]
 rw [he]
 unfold frontGen
 have hout:=AtlasD6GammaFrontRing.out_map e (C (C (C s))) (C (C X)) X (C (C (C c))) (C X) (C (C (C v0))) (C (C (C v1))) (C (C (C v2))) i
 rw [hout]
 have hC (a:A):e (C a)=φ a:=by simp [e]
 have hX:e X=x:=by simp [e]
 rw [hC,hC,hX,hC,hC,hC,hC,hC]
 have hx':x^3=2*((φ (C (C s)))^6-(φ (C X))^6):=by
  simpa [V2,genV,map_mul,map_sub,map_pow,map_ofNat] using hx
 have hz:=AtlasD6GammaFrontFieldZero.rawFront_L_nonzero_algclosed (φ (C (C s))) (φ (C X)) x (φ (C (C c))) (φ X) (φ (C (C v0))) (φ (C (C v1))) (φ (C (C v2))) hl hx'
 rw [←ring_source_field] at hz
 have hh:=congrFun (rawExpr_eval (rawFront (φ (C (C s))) (φ (C X)) x (φ (C (C c))) (φ X) (φ (C (C v0))) (φ (C (C v1))) (φ (C (C v2))))) i
 exact hh.trans (congrFun hz i)
#print axioms front_gen_remainder
end
end AtlasD6GammaFrontUniversal