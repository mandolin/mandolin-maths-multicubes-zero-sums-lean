import D6GammaLinkActual
namespace AtlasD6GammaLinkGeneric
open Polynomial AtlasD6GammaLinkActual AtlasD6GammaSplitUniversal
noncomputable section
variable {K:Type*}[Field K][CharZero K]
def Vg (s H a b q:K):K[X]:=2*(C s^6-(C H+X)^6)+(C a+X)*(C b+X)*(2*C q)
lemma Vg_expanded (s H a b q:K):
 Vg s H a b q=C (2*(s^6-H^6)+a*b*(2*q))+C (-12*H^5+2*q*(a+b))*X+C (-30*H^4+2*q)*X^2+C (-40*H^3)*X^3+C (-30*H^2)*X^4+C (-12*H)*X^5+C (-2:K)*X^6:=by
 unfold Vg
 simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]
 ring
lemma Vg_ne (s H a b q:K):Vg s H a b q≠0:=by
 intro hh
 have h:=congrArg (fun p:K[X]=>p.coeff 6) hh
 rw [Vg_expanded] at h
 simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
 norm_num at h
def G (s H a b q c L v0 v1 v2 j b0 c0 lam mu:K)(sh:Fin 7→K):K[X][X]:=
 cube (C (C s)) (C (C H+X)) X (C (C a+X)) (C (C b+X)) (C (C q)) (C (C c)) (C (C L))
 (C (C v0)) (C (C v1)) (C (C v2)) (C (C j)) (C (C b0)) (C (C c0)) (C (C lam)) (C (C mu)) (fun i=>C (C (sh i)))
lemma gen_rem (s H a b q c L v0 v1 v2 j b0 c0 lam mu:K)(sh:Fin 7→K):G s H a b q c L v0 v1 v2 j b0 c0 lam mu sh %ₘ (X^3-C (Vg s H a b q))=0:=by
 let F:=AlgebraicClosure (FractionRing (K[X]))
 let φ:K[X]→+*F:=(algebraMap (FractionRing (K[X])) F).comp (algebraMap (K[X]) (FractionRing (K[X])))
 have hi:Function.Injective φ:=(RingHom.injective (algebraMap (FractionRing (K[X])) F)).comp (IsFractionRing.injective (K[X]) (FractionRing (K[X])))
 have hv:φ (Vg s H a b q)≠0:=fun h=>Vg_ne s H a b q (hi (h.trans (map_zero φ).symm))
 have hn (z:K):φ (C z+X)≠0:=fun h=> (show (C z+X:K[X]).Monic from by rw [add_comm];exact monic_X_add_C z).ne_zero (hi (h.trans (map_zero φ).symm))
 let g:K[X][X]:=X^3-C (Vg s H a b q)
 have hg:g.Monic:=monic_X_pow_sub_C _ (by decide:3≠0)
 apply map_injective φ hi
 rw [Polynomial.map_zero,map_modByMonic φ hg]
 have hmap:g.map φ=X^3-C (φ (Vg s H a b q)):=by simp [g]
 change (G s H a b q c L v0 v1 v2 j b0 c0 lam mu sh).map φ %ₘ g.map φ=0
 rw [hmap,modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ (by decide:3≠0))]
 apply divides_cube _ hv
 intro x hx
 let e:K[X][X]→+*F:=eval₂RingHom φ x
 have he:((G s H a b q c L v0 v1 v2 j b0 c0 lam mu sh).map φ).eval x=e (G s H a b q c L v0 v1 v2 j b0 c0 lam mu sh):=by simp [e,Polynomial.eval_map]
 rw [he]
 unfold G
 have hm:=cube_map e (C (C s)) (C (C H+X)) X (C (C a+X)) (C (C b+X)) (C (C q)) (C (C c)) (C (C L)) (C (C v0)) (C (C v1)) (C (C v2)) (C (C j)) (C (C b0)) (C (C c0)) (C (C lam)) (C (C mu)) (fun i=>C (C (sh i)))
 rw [hm]
 have hC (v:K[X]):e (C v)=φ v:=by simp [e]
 have hX:e X=x:=by simp [e]
 simp only [hC,hX]
 apply cube_nonzero
 · simpa [Vg,map_mul,map_sub,map_pow,map_ofNat] using hx
 · exact mul_ne_zero (hn a) (hn b)
#print axioms gen_rem
end
end AtlasD6GammaLinkGeneric