import D6GammaLinkGeneric
namespace AtlasD6GammaLinkAll
open Polynomial AtlasD6GammaLinkGeneric AtlasD6GammaLinkActual AtlasD6GammaLanes AtlasD6GammaJoint AtlasD6GammaRawFirst
noncomputable section
variable {K:Type*}[Field K][CharZero K]
theorem cube_rem (s H a b q c L v0 v1 v2 j b0 c0 lam mu:K)(sh:Fin 7→K):
 cube (C s) (C H) X (C a) (C b) (C q) (C c) (C L) (C v0) (C v1) (C v2) (C j) (C b0) (C c0) (C lam) (C mu) (fun i=>C (sh i)) %ₘ
 (X^3-C (2*(s^6-H^6)+a*b*(2*q)))=0:=by
 let ψ:K[X]→+*K:=evalRingHom 0
 have h:=congrArg (Polynomial.map ψ) (gen_rem s H a b q c L v0 v1 v2 j b0 c0 lam mu sh)
 rw [Polynomial.map_zero,map_modByMonic ψ (monic_X_pow_sub_C _ (by decide:3≠0))] at h
 have hG:((X^3-C (Vg s H a b q)):K[X][X]).map ψ=X^3-C (2*(s^6-H^6)+a*b*(2*q)):=by simp [ψ,Vg,map_ofNat]
 have hP:(G s H a b q c L v0 v1 v2 j b0 c0 lam mu sh).map ψ=
 cube (C s) (C H) X (C a) (C b) (C q) (C c) (C L) (C v0) (C v1) (C v2) (C j) (C b0) (C c0) (C lam) (C mu) (fun i=>C (sh i)):=by
  unfold G
  change (mapRingHom ψ) (cube (C (C s)) (C (C H+X)) X (C (C a+X)) (C (C b+X)) (C (C q)) (C (C c)) (C (C L)) (C (C v0)) (C (C v1)) (C (C v2)) (C (C j)) (C (C b0)) (C (C c0)) (C (C lam)) (C (C mu)) (fun i=>C (C (sh i))))=_
  rw [cube_map]
  simp [ψ]
 rwa [hP,hG] at h
theorem cube_all_ring {F:Type*}[CommRing F](φ:K→+*F)(s H a b q c L v0 v1 v2 j b0 c0 lam mu:K)(sh:Fin 7→K)(x:F)
 (hx:x^3=φ (2*(s^6-H^6)+a*b*(2*q))):
 cube (φ s) (φ H) x (φ a) (φ b) (φ q) (φ c) (φ L) (φ v0) (φ v1) (φ v2) (φ j) (φ b0) (φ c0) (φ lam) (φ mu) (fun i=>φ (sh i))=0:=by
 have h:=cube_rem s H a b q c L v0 v1 v2 j b0 c0 lam mu sh
 obtain ⟨p,hp⟩:(X^3-C (2*(s^6-H^6)+a*b*(2*q)))∣cube (C s) (C H) X (C a) (C b) (C q) (C c) (C L) (C v0) (C v1) (C v2) (C j) (C b0) (C c0) (C lam) (C mu) (fun i=>C (sh i)):=
  (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ (by decide:3≠0))).mp h
 let e:K[X]→+*F:=eval₂RingHom φ x
 have Hq:=congrArg e hp
 rw [cube_map,map_mul] at Hq
 have hC (a:K):e (C a)=φ a:=by simp [e]
 have hX:e X=x:=by simp [e]
 have hg:e (X^3-C (2*(s^6-H^6)+a*b*(2*q)))=0:=by rw [map_sub,map_pow,hX,hC,hx,sub_self]
 rw [hg,zero_mul] at Hq
 simpa only [hC,hX] using Hq
theorem cube_all_field (s H x a b q c L v0 v1 v2 j b0 c0 lam mu:K)(sh:Fin 7→K)
 (hx:x^3=2*(s^6-H^6)+a*b*(2*q)):
 cube s H x a b q c L v0 v1 v2 j b0 c0 lam mu sh=0:=by
 have h:=cube_all_ring (RingHom.id K) s H a b q c L v0 v1 v2 j b0 c0 lam mu sh x (by simpa using hx)
 simpa using h
#print axioms cube_all_field
end
end AtlasD6GammaLinkAll