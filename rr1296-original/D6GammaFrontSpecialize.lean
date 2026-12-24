import D6GammaFrontUniversal
namespace AtlasD6GammaFrontSpecialize
open Polynomial AtlasD6GammaFrontUniversal AtlasD6GammaFrontRing AtlasD6GammaSplitUniversal AtlasD6GammaPure
noncomputable section
variable {K:Type*}[Field K][CharZero K]
theorem front_modByMonic (s H c L v0 v1 v2:K)(i:Fin 5):
 out (C s) (C H) X (C c) (C L) (C v0) (C v1) (C v2) i %ₘ (X^3-C (2*(s^6-H^6)))=0:=by
 let ψ:K[X][X]→+*K:=(evalRingHom H).comp (evalRingHom (C L))
 have h:=congrArg (Polynomial.map ψ) (front_gen_remainder s c v0 v1 v2 i)
 rw [Polynomial.map_zero,map_modByMonic ψ (monic_X_pow_sub_C _ (by decide:3≠0))] at h
 have hG:((X^3-C (V2 s)):K[X][X][X]).map ψ=X^3-C (2*(s^6-H^6)):=by
  simp [ψ,V2,genV,map_ofNat]
 have hP:(frontGen s c v0 v1 v2 i).map ψ=out (C s) (C H) X (C c) (C L) (C v0) (C v1) (C v2) i:=by
  unfold frontGen
  change (mapRingHom ψ) (out (C (C (C s))) (C (C X)) X (C (C (C c))) (C X) (C (C (C v0))) (C (C (C v1))) (C (C (C v2))) i)=_
  have hout:=AtlasD6GammaFrontRing.out_map (mapRingHom ψ) (C (C (C s))) (C (C X)) X (C (C (C c))) (C X) (C (C (C v0))) (C (C (C v1))) (C (C (C v2))) i
  rw [hout]
  simp [ψ]
 rwa [hP,hG] at h
theorem front_all_ring {A:Type*}[CommRing A](φ:K→+*A)(s H c L v0 v1 v2:K)(x:A)(hx:x^3=φ (2*(s^6-H^6)))(i:Fin 5):
 out (φ s) (φ H) x (φ c) (φ L) (φ v0) (φ v1) (φ v2) i=0:=by
 have h:=front_modByMonic s H c L v0 v1 v2 i
 obtain ⟨q,hq⟩: (X^3-C (2*(s^6-H^6)))∣out (C s) (C H) X (C c) (C L) (C v0) (C v1) (C v2) i:=
   (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ (by decide:3≠0))).mp h
 let e:K[X]→+*A:=eval₂RingHom φ x
 have Hq:=congrArg e hq
 rw [out_map,map_mul] at Hq
 have hC (a:K):e (C a)=φ a:=by simp [e]
 have hX:e X=x:=by simp [e]
 rw [hC,hC,hX,hC,hC,hC,hC,hC] at Hq
 have hg:e (X^3-C (2*(s^6-H^6)))=0:=by rw [map_sub,map_pow,hX,hC,hx,sub_self]
 rw [hg,zero_mul] at Hq
 exact Hq
theorem front_universal_cubic (s H c L v0 v1 v2:K)(i:Fin 5):
 let V:=2*(s^6-H^6)
 let φ:=AdjoinRoot.of (cubic V)
 out (φ s) (φ H) (AdjoinRoot.root (cubic V)) (φ c) (φ L) (φ v0) (φ v1) (φ v2) i=0:=by
 dsimp only
 exact front_all_ring _ _ _ _ _ _ _ _ _ (root_cube _) _
#print axioms front_universal_cubic
end
end AtlasD6GammaFrontSpecialize