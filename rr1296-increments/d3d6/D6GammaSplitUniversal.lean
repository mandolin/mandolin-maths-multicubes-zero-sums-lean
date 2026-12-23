import D6GammaSplitRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace AtlasD6GammaSplitUniversal
open Polynomial AtlasD6GammaSplitRing AtlasD6GammaPure
noncomputable section
variable {K:Type*}[Field K][CharZero K]
lemma divides_cube {F:Type*}[Field F][CharZero F][IsAlgClosed F] (V:F)(hv:V≠0)(f:F[X])
 (h:∀ x:F,x^3=V→f.eval x=0): (X^3-C V)∣f:=by
 classical
 by_cases hf:f=0
 · simp [hf]
 let g:F[X]:=X^3-C V
 have hg:g.Monic:=monic_X_pow_sub_C V (by decide:3≠0)
 have hs:g.Separable:=separable_X_pow_sub_C V (by norm_num: (3:F)≠0) hv
 apply (IsAlgClosed.splits g).dvd_of_roots_le_roots hg.ne_zero
 apply Multiset.le_iff_count.mpr
 intro x
 by_cases hx:x∈g.roots
 · have h1:=Polynomial.count_roots_le_one hs x
   have hx':x^3=V:=by
    have hz: g.eval x=0:=(mem_roots hg.ne_zero).mp hx
    simpa [g,sub_eq_zero] using hz
   have h2: 0 < f.roots.count x:=Multiset.count_pos.mpr ((mem_roots hf).mpr (h x hx'))
   omega
 · simp [Multiset.count_eq_zero_of_notMem hx]
def genV (s:K):K[X]:=2*(C s^6-X^6)
lemma genV_ne (s:K):genV s≠0:=by
 intro h
 unfold genV at h
 have h2:(2:K[X])≠0:=by norm_num
 have he:C s^6=(X:K[X])^6:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)
 rw [← map_pow] at he
 have H:=congrArg (fun f:K[X]=>f.coeff 6) he
 change (C (s^6)).coeff 6 = ((X:K[X])^6).coeff 6 at H
 rw [coeff_C, coeff_X_pow] at H
 norm_num at H
def genOut (s j b c:K)(i:Fin 5):K[X][X]:=out (C (C s)) (C X) X (C (C j)) (C (C b)) (C (C c)) i
theorem gen_remainder (s j b c:K)(i:Fin 5):
 genOut s j b c i %ₘ (X^3-C (genV s))=0:=by
 let L:=AlgebraicClosure (FractionRing (K[X]))
 let φ:K[X]→+*L:=(algebraMap (FractionRing (K[X])) L).comp (algebraMap (K[X]) (FractionRing (K[X])))
 have hi:Function.Injective φ:=(RingHom.injective (algebraMap (FractionRing (K[X])) L)).comp (IsFractionRing.injective (K[X]) (FractionRing (K[X])))
 have hv:φ (genV s)≠0:=fun h=>genV_ne s (hi (h.trans (map_zero φ).symm))
 let g:K[X][X]:=X^3-C (genV s)
 have hg:g.Monic:=monic_X_pow_sub_C _ (by decide:3≠0)
 apply map_injective φ hi
 rw [Polynomial.map_zero,map_modByMonic φ hg]
 have hmap:g.map φ=X^3-C (φ (genV s)):=by simp [g]
 change (genOut s j b c i).map φ %ₘ g.map φ=0
 rw [hmap,modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ (by decide:3≠0))]
 apply divides_cube _ hv
 intro x hx
 let e:K[X][X]→+*L:=eval₂RingHom φ x
 have he:((genOut s j b c i).map φ).eval x=e (genOut s j b c i):=by simp [e,eval_map]
 rw [he]
 unfold genOut
 rw [out_map]
 have hC (a:K[X]):e (C a)=φ a:=by simp [e]
 have hX:e X=x:=by simp [e]
 rw [hC,hC,hX,hC,hC,hC]
 apply out_field
 simpa [genV,map_mul,map_sub,map_pow,map_ofNat] using hx
#print axioms gen_remainder
end
end AtlasD6GammaSplitUniversal