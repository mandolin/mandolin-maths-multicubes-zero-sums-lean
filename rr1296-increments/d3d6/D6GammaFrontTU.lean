import D6GammaFrontI
namespace AtlasD6GammaFrontTU
open AtlasD6GammaFrontAlg AtlasD6GammaFrontActual AtlasD6GammaFrontCubic AtlasD6GammaFrontPhysical AtlasD6GammaFrontPolar AtlasD6GammaFrontGeometry AtlasD6GammaFrontScaling AtlasD6GammaFrontI AtlasD6GammaSplitBase
variable {K:Type*}[Field K][CharZero K]
def tau (s H:K):K:=s/H
def sig (s H x C J:K):K:=tau s H*(J/DD H x C)
def TT (s H x C L v0 v1 v2:K):K:=
 (tq s H x C L v0 v1 v2).1/(DD H x C*gQ s H x C L v0 v1 v2*II s H x C L v0 v1 v2*BB H x C L)
def UU (s H x C L v0 v1 v2:K):K:=
 H*(tq s H x C L v0 v1 v2).2/(s*gQ s H x C L v0 v1 v2*II s H x C L v0 v1 v2*BB H x C L)
lemma TU_read (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hs:s≠0)(hD:DD H x C≠0)
 (hg:gQ s H x C L v0 v1 v2≠0)(hI:II s H x C L v0 v1 v2≠0)(hB:BB H x C L≠0):
 TT s H x C L v0 v1 v2+sig s H x C J*UU s H x C L v0 v1 v2=
 qe J (tq s H x C L v0 v1 v2)/(DD H x C*gQ s H x C L v0 v1 v2*II s H x C L v0 v1 v2*BB H x C L):=by
 unfold TT UU sig tau qe
 field_simp <;> ring
lemma sig_neg (s H x C J:K):sig s H x C (-J)= -sig s H x C J:=by unfold sig;rw [neg_div,mul_neg]
theorem TU_norm_plus (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hs:s≠0)(hD:DD H x C≠0)
 (hg:gQ s H x C L v0 v1 v2≠0)(hI:II s H x C L v0 v1 v2≠0)(hB:BB H x C L≠0)
 (hJ:J^2= -rr H x C L)(hx:x^3=2*(s^6-H^6)):
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 let r:=r0 H x C L
 let z:=z0 H x
 let j:=J/DD H x C
 let h:=yy r z+j*xx r z
 let k:=yy r z-j*xx r z
 let d:=d0 r z
 TT s H x C L v0 v1 v2+sig s H x C J*UU s H x C L v0 v1 v2=
  -cnorm d P.a P.b 1*k/(A1 d P.a P.b M.b*(h*k)):=by
 dsimp only
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 let r:=r0 H x C L
 let z:=z0 H x
 let j:=J/DD H x C
 let h:=yy r z+j*xx r z
 let k:=yy r z-j*xx r z
 let d:=d0 r z
 let D:=DD H x C
 let g:=gQ s H x C L v0 v1 v2
 have hI':II s H x C L v0 v1 v2=D^3*g^2*A1 d P.a P.b M.b:=II_read _ _ _ _ _ _ _ _ _ hH hD hJ hx hg
 have hB':BB H x C L=D^4*h*k:=BB_read _ _ _ _ _ hH hD hJ
 have hh:qe (-J) (hh H x C L)=D^2*k:=by
  rw [h_read _ _ _ _ _ hH hD]
  unfold k j D
  ring
 have hA:A1 d P.a P.b M.b≠0:=by intro he;apply hI;rw [hI',he,mul_zero]
 have hk:h*k≠0:=by intro he;apply hB;rw [hB',mul_assoc,he,mul_zero]
 have hp:P.c=1:=vn_c _ _ _ _ _ _ _ _ _ hJ hg
 have hN:cn (dd s H x C L) (pc (wQ s H x C L v0 v1 v2) J)=D^6*g^3*cnorm d P.a P.b 1:=by
  rw [w_norm _ _ _ _ _ _ _ _ _ hH hx hJ hg hD]
  change D^6*g^3*cn d P=_
  unfold cn;rw [hp]
 rw [TU_read _ _ _ _ _ _ _ _ _ hH hs hD hg hI hB,pc_tq _ _ _ _ _ _ _ _ _ hJ,hN,hh,hI',hB']
 change -(D^6*g^3*cnorm d P.a P.b 1)*(D^2*k)/(D*g*(D^3*g^2*A1 d P.a P.b M.b)*(D^4*h*k))= -cnorm d P.a P.b 1*k/(A1 d P.a P.b M.b*(h*k))
 have hh0:h≠0:=fun he=>hk (by rw [he,zero_mul])
 have hk0:k≠0:=fun he=>hk (by rw [he,mul_zero])
 have hD0:D≠0:=hD
 have hg0:g≠0:=hg
 field_simp [hD0,hg0,hA,hh0,hk0] <;> ring
#print axioms TU_norm_plus
end AtlasD6GammaFrontTU