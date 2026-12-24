import D5AtlasRawSeedCommon
namespace D5AtlasRawSeedGuardComplete
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawSeedOpen D5AtlasRawSeedInvolution
open D5AtlasRawSeedCommon D5AtlasRawGuardGrid
variable {K:Type*}[Field K][CharZero K]
def tau (A:Fin 5→K):Fin 5→K:=![A 2,A 0,A 1,A 3,A 4]
theorem tau_cube (A:Fin 5→K):cube (tau A)=cube A:=by simp [cube,tau];ring
theorem tau_uvx (A:Fin 5→K):U (tau A)=A 2+A 1∧V (tau A)=A 0+A 3∧X (tau A)=A 2-A 1:=by simp [tau,U,V,X]
theorem Araw_scaled (A:Fin 5→K)(c r w s:K)(H:Sraw c r w=fun i=>s*tau A i):
    Araw c r w=fun i=>s*A i:=by
  funext i
  fin_cases i <;> simp [Araw,H,tau]
theorem polar_scale (A P:Fin 5→K)(s:K):
    polar (fun i=>s*A i) P=s^2*polar A P∧
    polar P (fun i=>s*A i)=s*polar P A:=by
  constructor <;> unfold polar <;> ring
theorem secant_scale (A P:Fin 5→K)(s:K):
    secant (fun i=>s*A i) P=fun i=>s^2*secant A P i:=by
  have ⟨hd,hq⟩:=polar_scale A P s
  funext i
  unfold secant
  rw [hd,hq]
  ring
theorem scalar_guard_of_post (P:Fin 5→K)(c r w:K)
    (hc:c≠0)(hr:r≠0)(hd:polar (Araw c r w) P≠0)(hq:polar P (Araw c r w)≠0)
    (H:post (secant (Araw c r w) P)≠0):scalarGuard P c r w≠0:=by
  unfold scalarGuard
  unfold post at H
  dsimp only
  simp only [mul_ne_zero_iff] at H ⊢
  tauto
theorem choose_signed_root [IsAlgClosed K](a b y x:K)
    (ha:a≠0)(hb:b≠0)(hx:x≠0):
    ∃ c:K,c≠0∧a= -c^2*b∧y+c*x≠0:=by
  obtain ⟨c,hc⟩:=IsAlgClosed.exists_pow_nat_eq (-a/b) (n:=2) (by decide)
  have hn:c≠0:=by intro E;rw [E,zero_pow (by decide:2≠0)] at hc;exact (div_ne_zero (neg_ne_zero.mpr ha) hb) hc.symm
  have H:a= -c^2*b:=by rw [hc];field_simp
  by_cases h:y+c*x=0
  · refine ⟨-c,neg_ne_zero.mpr hn,by rw [neg_sq];exact H,?_⟩
    intro J
    apply mul_ne_zero (mul_ne_zero (by norm_num: (2:K)≠0) hn) hx
    linear_combination h-J
  · exact ⟨c,hn,H,h⟩
/-- Purely elementary simultaneous seed guard theorem. Only use actual
integer point rank certificate, two-support forms, and secant involution. -/
theorem actual_guard_ext [IsAlgClosed K](P:Fin 5→K)(hP:∃ k,P k≠0)(hC:cube P=0):
    ∃ c r w:K,scalarGuard P c r w≠0:=by
  obtain ⟨ci,ri,wi,H⟩:=common_seed P hP
  let Q:=Sraw (ci:K) (ri:K) (wi:K)
  let A:=secant Q P
  have Hd:polar Q P≠0:=H 0
  have Hq:polar P Q≠0:=H 1
  have HU:U (tau A)≠0:=by rw [(tau_uvx A).1,add_comm];exact H 2
  have HV:V (tau A)≠0:=by rw [(tau_uvx A).2.1];exact H 3
  have HX:X (tau A)≠0:=by rw [(tau_uvx A).2.2];exact H 4
  have Hpost:post Q≠0:=H 5
  have HCQ:cube Q=0:=by
    unfold Q
    simp [cube,Sraw]
    ring
  have HCA:cube A=0:=secant_cubic Q P HCQ hC
  obtain ⟨c,hc,hU,hR⟩:=choose_signed_root (U (tau A)) (V (tau A)) (Y (tau A)) (X (tau A)) HU HV HX
  let r:K:=(Y (tau A)+c*X (tau A))/V (tau A)
  let w:K:=Z (tau A)/V (tau A)
  let s:K:=12*c*r/V (tau A)
  have hr:r≠0:=div_ne_zero hR HV
  have hs:s≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hr) HV
  have E:Araw c r w=fun i=>s*A i:=Araw_scaled A c r w s (seed_open_inverse (tau A) c ((tau_cube A).trans HCA) HV hc hU hr)
  obtain ⟨ha,hq,HA⟩:=secant_open_inverse Q P hC Hd Hq
  have Hnew:post (secant (Araw c r w) P)≠0:=by
    rw [E,secant_scale,show secant A P=fun i=> -(polar P Q)^3*Q i from HA]
    have HH:(fun i:Fin 5=>s^2*(-(polar P Q)^3*Q i))=(fun i=> (s^2*(-(polar P Q)^3))*Q i):=by funext i;ring
    rw [HH,post_scale]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hs) (neg_ne_zero.mpr (pow_ne_zero _ Hq)))) Hpost
  have Hda:polar (Araw c r w) P≠0:=by rw [E,(polar_scale A P s).1];exact mul_ne_zero (pow_ne_zero _ hs) ha
  have Hqa:polar P (Araw c r w)≠0:=by rw [E,(polar_scale A P s).2];exact mul_ne_zero hs hq
  exact ⟨c,r,w,scalar_guard_of_post P c r w hc hr Hda Hqa Hnew⟩

theorem guard_nonzero (P:Fin 5→K)(hP:∃ k,P k≠0)(hC:cube P=0):guardPoly P≠0:=by
  let E:=AlgebraicClosure K
  let f:K→+*E:=algebraMap K E
  let P':Fin 5→E:=fun i=>f (P i)
  have hP':∃ k,P' k≠0:=by
    obtain ⟨k,hk⟩:=hP
    exact ⟨k,fun H=>hk (f.injective (by simpa [P',f] using H))⟩
  have HC':cube P'=0:=by
    have H:=congrArg f hC
    simpa [cube,P',map_add,map_pow] using H
  obtain ⟨c,r,w,H⟩:=actual_guard_ext P' hP' HC'
  exact guard_ext_nonzero f P (![c,r,w]) H
#print axioms Araw_scaled
#print axioms scalar_guard_of_post
#print axioms choose_signed_root
#print axioms actual_guard_ext
#print axioms guard_nonzero
end D5AtlasRawSeedGuardComplete


