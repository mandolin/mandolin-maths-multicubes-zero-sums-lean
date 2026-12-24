import D6GammaFrontPolar
namespace AtlasD6GammaFrontScaling
open AtlasD6GammaFrontAlg AtlasD6GammaFrontActual AtlasD6GammaFrontCubic AtlasD6GammaFrontPhysical AtlasD6GammaFrontTransport AtlasD6GammaFrontPolar AtlasD6GammaFrontGeometry AtlasD6GammaSplitBase
variable {K:Type*}[Field K][CharZero K]
theorem w_scale (s H x C L v0 v1 v2 J:K)(hJ:J^2= -rr H x C L)(hg:gQ s H x C L v0 v1 v2≠0)(hD:DD H x C≠0):
 let D:=DD H x C
 let g:=gQ s H x C L v0 v1 v2
 let p:=vn s H x C L v0 v1 v2 J
 pc (wQ s H x C L v0 v1 v2) J=⟨g*D^2*p.a,g*D*p.b,g⟩:=by
 dsimp only
 let V:=pc (vQ s H x C L v0 v1 v2) J
 let M:=pc (vQ s H x C L v0 v1 v2) (-J)
 have hG:gQ s H x C L v0 v1 v2=V.c*M.c:=g_read _ _ _ _ _ _ _ _ _ hJ
 have hV:V.c≠0:=by intro hz;apply hg;rw [hG,hz,zero_mul]
 rw [pc_w _ _ _ _ _ _ _ _ _ hJ]
 change sc M.c V=_
 unfold vn AtlasD6GammaFrontTransport.normalize
 change sc M.c V=⟨gQ s H x C L v0 v1 v2*(DD H x C)^2*(sc (1/V.c) (AtlasD6GammaFrontTransport.trans (DD H x C) V)).a,gQ s H x C L v0 v1 v2*(DD H x C)*(sc (1/V.c) (AtlasD6GammaFrontTransport.trans (DD H x C) V)).b,gQ s H x C L v0 v1 v2⟩
 rw [hG]
 ext <;> simp [sc,AtlasD6GammaFrontTransport.trans] <;> field_simp <;> ring
theorem w_norm (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hx:x^3=2*(s^6-H^6))
 (hJ:J^2= -rr H x C L)(hg:gQ s H x C L v0 v1 v2≠0)(hD:DD H x C≠0):
 cn (dd s H x C L) (pc (wQ s H x C L v0 v1 v2) J)=
 (DD H x C)^6*(gQ s H x C L v0 v1 v2)^3*cn (d0 (r0 H x C L) (z0 H x)) (vn s H x C L v0 v1 v2 J):=by
 rw [w_scale _ _ _ _ _ _ _ _ _ hJ hg hD,dd_norm _ _ _ _ _ hH hD hx]
 unfold cn cnorm
 rw [vn_c _ _ _ _ _ _ _ _ _ hJ hg]
 ring
theorem h_read (H x C L J:K)(hH:H≠0)(hD:DD H x C≠0):
 qe J (hh H x C L)=(DD H x C)^2*(yy (r0 H x C L) (z0 H x)+(J/DD H x C)*xx (r0 H x C L) (z0 H x)):=by
 rw [←YY_norm _ _ _ _ hH hD,←XX_norm _ _ _ _ hH hD]
 unfold hh qe
 field_simp <;> ring
theorem BB_read (H x C L J:K)(hH:H≠0)(hD:DD H x C≠0)(hJ:J^2= -rr H x C L):
 BB H x C L=(DD H x C)^4*(yy (r0 H x C L) (z0 H x)+(J/DD H x C)*xx (r0 H x C L) (z0 H x))*(yy (r0 H x C L) (z0 H x)-(J/DD H x C)*xx (r0 H x C L) (z0 H x)):=by
 unfold BB
 rw [qe_norm _ _ _ hJ,h_read _ _ _ _ _ hH hD,h_read _ _ _ _ _ hH hD]
 ring
#print axioms w_norm
#print axioms BB_read
end AtlasD6GammaFrontScaling