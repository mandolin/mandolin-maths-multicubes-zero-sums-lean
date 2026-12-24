import D6GammaSplitUniversal
namespace AtlasD6GammaSplitSpecialize
open Polynomial AtlasD6GammaSplitUniversal AtlasD6GammaSplitRing AtlasD6GammaPure
noncomputable section
variable {K:Type*}[Field K][CharZero K]
theorem split_modByMonic (s H0 j b c:K)(i:Fin 5):
 out (C s) (C H0) X (C j) (C b) (C c) i %ₘ (X^3-C (2*(s^6-H0^6)))=0:=by
 let ψ:K[X]→+*K:=evalRingHom H0
 have h:=congrArg (Polynomial.map ψ) (gen_remainder s j b c i)
 rw [Polynomial.map_zero,map_modByMonic ψ (monic_X_pow_sub_C _ (by decide:3≠0))] at h
 have hG:((X^3-C (genV s)):K[X][X]).map ψ=X^3-C (2*(s^6-H0^6)):=by
  simp [ψ,genV,map_ofNat]
 have hP:(genOut s j b c i).map ψ=out (C s) (C H0) X (C j) (C b) (C c) i:=by
  unfold genOut
  change (mapRingHom ψ) (out (C (C s)) (C X) X (C (C j)) (C (C b)) (C (C c)) i)=_
  rw [out_map]
  simp [ψ]
 rwa [hP,hG] at h
theorem split_all_ring {L:Type*}[CommRing L](φ:K→+*L)(s H0 j b c:K)(x:L)
 (hx:x^3=φ (2*(s^6-H0^6)))(i:Fin 5):
 out (φ s) (φ H0) x (φ j) (φ b) (φ c) i=0:=by
 have h:=split_modByMonic s H0 j b c i
 obtain ⟨q,hq⟩: (X^3-C (2*(s^6-H0^6)))∣out (C s) (C H0) X (C j) (C b) (C c) i:=
   (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ (by decide:3≠0))).mp h
 let e:K[X]→+*L:=eval₂RingHom φ x
 have H:=congrArg e hq
 rw [out_map,map_mul] at H
 have hC (a:K):e (C a)=φ a:=by simp [e]
 have hX:e X=x:=by simp [e]
 rw [hC,hC,hX,hC,hC,hC] at H
 have hg:e (X^3-C (2*(s^6-H0^6)))=0:=by rw [map_sub,map_pow,hX,hC,hx,sub_self]
 rw [hg,zero_mul] at H
 exact H
theorem split_universal_cubic (s H0 j b c:K)(i:Fin 5):
 let V:=2*(s^6-H0^6)
 let φ:=AdjoinRoot.of (cubic V)
 out (φ s) (φ H0) (AdjoinRoot.root (cubic V)) (φ j) (φ b) (φ c) i=0:=by
 dsimp only
 exact split_all_ring _ _ _ _ _ _ _ (root_cube _) _
#print axioms split_universal_cubic
end
end AtlasD6GammaSplitSpecialize