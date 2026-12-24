import D6GammaFrontTU
namespace AtlasD6GammaFrontNormalized
open AtlasD6GammaFrontWh AtlasD6GammaFrontAlg AtlasD6GammaFrontActual AtlasD6GammaFrontCubic AtlasD6GammaFrontPhysical AtlasD6GammaFrontPolar AtlasD6GammaFrontGeometry AtlasD6GammaFrontScaling AtlasD6GammaFrontI AtlasD6GammaFrontTU AtlasD6GammaFrontNorm AtlasD6GammaFrontStage AtlasD6GammaSplitBase AtlasD6GammaRawFirst
variable {K:Type*}[Field K][CharZero K]
theorem front_normalized_zero (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hs:s≠0)(hD:DD H x C≠0)
 (hg:gQ s H x C L v0 v1 v2≠0)(hI:II s H x C L v0 v1 v2≠0)(hB:BB H x C L≠0)
 (hJ:J^2= -rr H x C L)(hJ0:J≠0)(hx:x^3=2*(s^6-H^6)):
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 let σ:=sig s H x C J
 rawFirst (1:K) (AtlasD6GammaSplitBase.r σ) (AtlasD6GammaSplitBase.B P.b M.b) (AtlasD6GammaSplitBase.G σ P.b M.b)
  (TT s H x C L v0 v1 v2) (UU s H x C L v0 v1 v2) (tau s H)=0:=by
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
 let σ:=sig s H x C J
 let T:=TT s H x C L v0 v1 v2
 let U:=UU s H x C L v0 v1 v2
 have hI':II s H x C L v0 v1 v2=D^3*g^2*A1 d P.a P.b M.b:=II_read _ _ _ _ _ _ _ _ _ hH hD hJ hx hg
 have hB':BB H x C L=D^4*h*k:=BB_read _ _ _ _ _ hH hD hJ
 have hA:A1 d P.a P.b M.b≠0:=by intro he;apply hI;rw [hI',he,mul_zero]
 have hk:h*k≠0:=by intro he;apply hB;rw [hB',mul_assoc,he,mul_zero]
 have hj:j^2= -r:=rr_norm _ _ _ _ _ hD hJ
 have hsigma:σ≠0:=mul_ne_zero (div_ne_zero hs hH) (div_ne_zero hJ0 hD)
 obtain ⟨ha,hP⟩:=vn_polar_ab s H x C L v0 v1 v2 J hH hD hJ hx hg
 change M.a=am P.a P.b M.b at ha
 change P.a*am P.a P.b M.b+d*(P.b+M.b)+Z r z*A1 d P.a P.b M.b=0 at hP
 have hAeq:A1 d M.a M.b P.b=A1 d P.a P.b M.b:=by rw [ha];unfold A1 am;ring
 have hp:T+σ*U= -cnorm d P.a P.b 1*k/(A1 d P.a P.b M.b*(h*k)):=TU_norm_plus _ _ _ _ _ _ _ _ _ hH hs hD hg hI hB hJ hx
 have hm0:=TU_norm_plus s H x C L v0 v1 v2 (-J) hH hs hD hg hI hB (negJ _ _ hJ) hx
 dsimp only at hm0
 rw [sig_neg,neg_neg] at hm0
 have hminus:T-σ*U= -cnorm d (am P.a P.b M.b) M.b 1*h/(A1 d P.a P.b M.b*(h*k)):=by
  change T+ -σ*U= -cnorm d M.a M.b 1*(yy r z-((-J)/D)*xx r z)/(A1 d M.a M.b P.b*((yy r z+((-J)/D)*xx r z)*(yy r z-((-J)/D)*xx r z))) at hm0
  rw [hAeq,ha] at hm0
  have hj1:yy r z-((-J)/D)*xx r z=h:=by unfold h j;ring
  have hj2:yy r z+((-J)/D)*xx r z=k:=by unfold k j;ring
  rw [hj1,hj2] at hm0
  simpa only [neg_mul,sub_eq_add_neg,mul_comm k h] using hm0
 have hd:d-(Z r z)^3=3*h*k/4:=geom_norm r z j hj
 obtain ⟨hm,hm1,hp1⟩:=norm_front σ P.b M.b P.a d (Z r z) h k T U hsigma hP hd hA hk hp hminus
 have hSig:σ^6-1=4*d:=by
  have h6:j^6= -(r^3):=by
   calc
    j^6=(j^2)^3:=by ring
    _= _:=by rw [hj];ring
  have hτ:(tau s H)^6=1+4*z^3:=cube_scale _ _ _ hH hx
  change (tau s H*j)^6-1=4*d
  rw [mul_pow,hτ,h6]
  unfold d d0
  ring
 exact front_raw σ P.b M.b P.a d T U (Z r z) h k (tau s H) j hsigma hm hm1 hp1 hSig hP rfl (geom1 r z j hj) (geom2 r z j hj)
#print axioms front_normalized_zero
end AtlasD6GammaFrontNormalized