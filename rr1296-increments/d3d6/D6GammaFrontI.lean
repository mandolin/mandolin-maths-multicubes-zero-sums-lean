import D6GammaFrontScaling
namespace AtlasD6GammaFrontI
open AtlasD6GammaFrontAlg AtlasD6GammaFrontActual AtlasD6GammaFrontCubic AtlasD6GammaFrontPhysical AtlasD6GammaFrontTransport AtlasD6GammaFrontPolar AtlasD6GammaFrontGeometry AtlasD6GammaFrontScaling AtlasD6GammaSplitBase
variable {K:Type*}[Field K][CharZero K]
lemma vn_polar_ab (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hD:DD H x C≠0)
 (hJ:J^2= -rr H x C L)(hx:x^3=2*(s^6-H^6))(hg:gQ s H x C L v0 v1 v2≠0):
 let d:=d0 (r0 H x C L) (z0 H x)
 let Z0:=Z (r0 H x C L) (z0 H x)
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 M.a=am P.a P.b M.b ∧ P.a*am P.a P.b M.b+d*(P.b+M.b)+Z0*A1 d P.a P.b M.b=0:=by
 dsimp only
 let d:=d0 (r0 H x C L) (z0 H x)
 let Z0:=Z (r0 H x C L) (z0 H x)
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 have hp:P.c=1:=vn_c _ _ _ _ _ _ _ _ _ hJ hg
 have hm:M.c=1:=vn_c _ _ _ _ _ _ _ _ _ (negJ _ _ hJ) hg
 obtain ⟨h0,h1⟩:=vn_product s H x C L v0 v1 v2 J hH hD hJ hx
 change (cm d P M).c=0 at h0
 change (cm d P M).a+Z0*(cm d P M).b=0 at h1
 simp only [cm,hp,hm,mul_one,one_mul] at h0 h1
 have ha:M.a=am P.a P.b M.b:=by unfold am;linear_combination h0
 refine ⟨ha,?_⟩
 rw [ha] at h1
 unfold A1 am at *
 linear_combination h1
theorem II_read (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hD:DD H x C≠0)
 (hJ:J^2= -rr H x C L)(hx:x^3=2*(s^6-H^6))(hg:gQ s H x C L v0 v1 v2≠0):
 let d:=d0 (r0 H x C L) (z0 H x)
 let D:=DD H x C
 let g:=gQ s H x C L v0 v1 v2
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 II s H x C L v0 v1 v2=D^3*g^2*A1 d P.a P.b M.b:=by
 dsimp only
 let w:=wQ s H x C L v0 v1 v2
 let R:=rr H x C L
 have hsum:2*(w.a.1*w.b.1+R*w.a.2*w.b.2)=
   (pc w J).a*(pc w (-J)).b+(pc w (-J)).a*(pc w J).b:=by
  unfold pc qe
  linear_combination 2*w.a.2*w.b.2*hJ
 unfold II
 change dd s H x C L*gQ s H x C L v0 v1 v2*gQ s H x C L v0 v1 v2+2*(w.a.1*w.b.1+R*w.a.2*w.b.2)=_
 rw [hsum]
 unfold w
 rw [w_scale _ _ _ _ _ _ _ _ _ hJ hg hD,w_scale _ _ _ _ _ _ _ _ _ (negJ _ _ hJ) hg hD,dd_norm _ _ _ _ _ hH hD hx]
 have ha:=(vn_polar_ab s H x C L v0 v1 v2 J hH hD hJ hx hg).1
 try dsimp only at ha
 rw [ha]
 unfold A1 am
 ring
#print axioms II_read
end AtlasD6GammaFrontI