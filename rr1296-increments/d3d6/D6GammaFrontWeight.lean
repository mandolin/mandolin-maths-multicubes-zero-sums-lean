import D6GammaFrontNormalized
namespace AtlasD6GammaFrontWeight
open AtlasD6GammaFrontAlg AtlasD6GammaFrontActual AtlasD6GammaFrontCubic AtlasD6GammaFrontPhysical AtlasD6GammaFrontWh AtlasD6GammaFrontPolar AtlasD6GammaFrontGeometry AtlasD6GammaFrontScaling AtlasD6GammaFrontI AtlasD6GammaFrontTU AtlasD6GammaFrontNormalized AtlasD6GammaSplitBase AtlasD6GammaRawFirst AtlasD6GammaWeights
variable {K:Type*}[Field K][CharZero K]
lemma bg_read (s H x C L v0 v1 v2 J:K)(hJ:J^2= -rr H x C L)(hJ0:J≠0)(hg:gQ s H x C L v0 v1 v2≠0)(hD:DD H x C≠0)(hH:H≠0)(hs:s≠0):
 let D:=DD H x C
 let g:=gQ s H x C L v0 v1 v2
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 let w:=wQ s H x C L v0 v1 v2
 let σ:=sig s H x C J
 AtlasD6GammaSplitBase.B P.b M.b=w.b.1/(D*g) ∧ AtlasD6GammaSplitBase.G σ P.b M.b=H*w.b.2/(s*g):=by
 dsimp only
 let D:=DD H x C
 let g:=gQ s H x C L v0 v1 v2
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 let w:=wQ s H x C L v0 v1 v2
 have h0:=congrArg Cub.b (w_scale s H x C L v0 v1 v2 J hJ hg hD)
 have h1:=congrArg Cub.b (w_scale s H x C L v0 v1 v2 (-J) (negJ _ _ hJ) hg hD)
 change w.b.1+J*w.b.2=g*D*P.b at h0
 change w.b.1+(-J)*w.b.2=g*D*M.b at h1
 have hb:AtlasD6GammaSplitBase.B P.b M.b=w.b.1/(D*g):=by
  unfold AtlasD6GammaSplitBase.B
  have hhD:D≠0:=hD
  have hhg:g≠0:=hg
  field_simp [hhD,hhg]
  linear_combination -(h0+h1)
 have hG:AtlasD6GammaSplitBase.G (sig s H x C J) P.b M.b=H*w.b.2/(s*g):=by
  unfold AtlasD6GammaSplitBase.G sig tau
  change (P.b-M.b)/(2*(s/H*(J/D)))=H*w.b.2/(s*g)
  have hhD:D≠0:=hD
  have hhg:g≠0:=hg
  field_simp [hhD,hhg,hJ0]
  linear_combination -(h0-h1)
 exact ⟨hb,hG⟩
lemma weight_rawR (H s D g I B rh J:K)(hH:H≠0)(hD:D≠0)(hJ:J^2= -(D*rh)):
 let HH:=s*D*g*I*B
 HH*s^3*g*I*B*rh=(H*HH)^2* (-(s/H*(J/D))^2):=by
 dsimp only
 field_simp
 linear_combination s^4*g^2*I^2*B^2*hJ
lemma raw_vector_weighted (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hs:s≠0)(hD:DD H x C≠0)
 (hg:gQ s H x C L v0 v1 v2≠0)(hI:II s H x C L v0 v1 v2≠0)(hB:BB H x C L≠0)
 (hJ:J^2= -rr H x C L)(hJ0:J≠0):
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 let σ:=sig s H x C J
 let w:=H*HH s H x C L v0 v1 v2
 rawFront s H x C L v0 v1 v2=
 ![w,w^2*AtlasD6GammaSplitBase.r σ,w^2*AtlasD6GammaSplitBase.B P.b M.b,w*AtlasD6GammaSplitBase.G σ P.b M.b,
 w^3*TT s H x C L v0 v1 v2,w^2*UU s H x C L v0 v1 v2,w*tau s H]:=by
 dsimp only
 obtain ⟨hb,hG⟩:=bg_read s H x C L v0 v1 v2 J hJ hJ0 hg hD hH hs
 try dsimp only at hb hG
 rw [hb,hG]
 have hr:=weight_rawR H s (DD H x C) (gQ s H x C L v0 v1 v2) (II s H x C L v0 v1 v2) (BB H x C L) (rh H L) J hH hD hJ
 try dsimp only at hr
 funext i
 fin_cases i
 · simp [rawFront]
 · simp only [rawFront,Matrix.cons_val_one,AtlasD6GammaSplitBase.r,sig,tau,HH]
   exact hr
 · simp [rawFront,HH];field_simp <;> ring
 · simp [rawFront,HH];field_simp <;> ring
 · simp [rawFront,HH,TT];field_simp <;> ring
 · simp [rawFront,HH,UU];field_simp <;> ring
 · simp [rawFront,HH,tau];field_simp
#print axioms raw_vector_weighted
end AtlasD6GammaFrontWeight