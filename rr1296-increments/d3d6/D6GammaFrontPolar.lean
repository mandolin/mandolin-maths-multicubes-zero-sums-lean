import D6GammaFrontActual
namespace AtlasD6GammaFrontPolar
open AtlasD6GammaFrontAlg AtlasD6GammaFrontActual AtlasD6GammaFrontCubic AtlasD6GammaFrontPhysical AtlasD6GammaFrontWh AtlasD6GammaFrontTransport AtlasD6GammaFrontGeometry AtlasD6GammaSplitBase
variable {K:Type*}[Field K][CharZero K]
def vn (s H x C L v0 v1 v2 J:K):Cub K:=
 normalize (AtlasD6GammaFrontTransport.trans (DD H x C) (pc (vQ s H x C L v0 v1 v2) J))
lemma vn_c (s H x C L v0 v1 v2 J:K)(hJ:J^2= -rr H x C L)(hg:gQ s H x C L v0 v1 v2≠0):
 (vn s H x C L v0 v1 v2 J).c=1:=by
 unfold vn;apply normalize_c
 change (pc (vQ s H x C L v0 v1 v2) J).c≠0
 intro he;apply hg;rw [g_read _ _ _ _ _ _ _ _ _ hJ,he,zero_mul]
lemma negJ (J R:K)(h:J^2= -R):(-J)^2= -R:=by rw [neg_sq,h]
theorem vn_product (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hD:DD H x C≠0)
 (hJ:J^2= -rr H x C L)(hx:x^3=2*(s^6-H^6)):
 let d:=d0 (r0 H x C L) (z0 H x)
 let Z0:=Z (r0 H x C L) (z0 H x)
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 (cm d P M).c=0 ∧ (cm d P M).a+Z0*(cm d P M).b=0:=by
 dsimp only
 let d:=d0 (r0 H x C L) (z0 H x)
 let Z0:=Z (r0 H x C L) (z0 H x)
 let D:=DD H x C
 let r:=r0 H x C L
 let z:=z0 H x
 let wp:=wh H x C L J
 let wm:=wh H x C L (-J)
 let up:=pc (uQ v0 v1 v2) J
 let um:=pc (uQ v0 v1 v2) (-J)
 have hdd:dd s H x C L=D^3*d:=dd_norm _ _ _ _ _ hH hD hx
 have hp:pc (vQ s H x C L v0 v1 v2) J=vp (D^3*d) wp up um:=by rw [pc_v _ _ _ _ _ _ _ _ _ hJ,hdd]
 have hm:pc (vQ s H x C L v0 v1 v2) (-J)=vm (D^3*d) wm up um:=by
  rw [pc_v _ _ _ _ _ _ _ _ _ (negJ _ _ hJ),hdd]
  simp [vm,vp,wp,wm,up,um]
 have h:=transport_product D d wp wm up um hD
 dsimp only at h
 have hwp:AtlasD6GammaFrontTransport.trans D wp=whn r z C L (J/D):=wh_norm _ _ _ _ _ hH hD
 have hwm:AtlasD6GammaFrontTransport.trans D wm=whn r z C L (-(J/D)):=by
  rw [show -(J/D)=(-J)/D by ring]
  exact wh_norm _ _ _ _ _ hH hD
 have hh:=whn_product r z C L (J/D) (rr_norm _ _ _ _ _ hD hJ) (L_norm _ _ _ _ hH hD)
 dsimp only at hh
 rw [hwp,hwm] at h
 change (cm d (vn s H x C L v0 v1 v2 J) (vn s H x C L v0 v1 v2 (-J))).c=0 ∧
  (cm d (vn s H x C L v0 v1 v2 J) (vn s H x C L v0 v1 v2 (-J))).a+Z0*(cm d (vn s H x C L v0 v1 v2 J) (vn s H x C L v0 v1 v2 (-J))).b=0
 unfold vn
 rw [hp,hm,h]
 constructor
 · simp only [sc]
   have hz:(cm d (whn r z C L (J/D)) (whn r z C L (-(J/D)))).c=0:=hh.1
   rw [hz,mul_zero]
 · simp only [sc]
   linear_combination (((1/(AtlasD6GammaFrontTransport.trans D (vp (D^3*d) wp up um)).c)*(1/(AtlasD6GammaFrontTransport.trans D (vm (D^3*d) wm up um)).c))*(D^6*D^6)*(cn d (AtlasD6GammaFrontTransport.trans D up)*cn d (AtlasD6GammaFrontTransport.trans D um)))*hh.2
#print axioms vn_product
end AtlasD6GammaFrontPolar