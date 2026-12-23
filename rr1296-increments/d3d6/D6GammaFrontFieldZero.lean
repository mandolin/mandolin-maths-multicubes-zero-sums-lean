import D6GammaFrontWeight
namespace AtlasD6GammaFrontFieldZero
open AtlasD6GammaFrontActual AtlasD6GammaFrontPhysical AtlasD6GammaFrontWeight AtlasD6GammaFrontNormalized AtlasD6GammaFrontPolar AtlasD6GammaFrontTU AtlasD6GammaRawFirst AtlasD6GammaWeights
variable {K:Type*}[Field K][CharZero K]
theorem rawFront_conditional_zero (s H x C L v0 v1 v2 J:K)(hH:H≠0)(hs:s≠0)(hD:DD H x C≠0)
 (hg:gQ s H x C L v0 v1 v2≠0)(hI:II s H x C L v0 v1 v2≠0)(hB:BB H x C L≠0)
 (hJ:J^2= -rr H x C L)(hJ0:J≠0)(hx:x^3=2*(s^6-H^6)):
 rawFirst (rawFront s H x C L v0 v1 v2 0) (rawFront s H x C L v0 v1 v2 1) (rawFront s H x C L v0 v1 v2 2) (rawFront s H x C L v0 v1 v2 3) (rawFront s H x C L v0 v1 v2 4) (rawFront s H x C L v0 v1 v2 5) (rawFront s H x C L v0 v1 v2 6)=0:=by
 have hw:=raw_vector_weighted s H x C L v0 v1 v2 J hH hs hD hg hI hB hJ hJ0
 rw [hw]
 dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
 have hz:=front_normalized_zero s H x C L v0 v1 v2 J hH hs hD hg hI hB hJ hJ0 hx
 try dsimp only at hz
 let w:=H*HH s H x C L v0 v1 v2
 let P:=vn s H x C L v0 v1 v2 J
 let M:=vn s H x C L v0 v1 v2 (-J)
 let σ:=sig s H x C J
 change rawFirst w (w^2*AtlasD6GammaSplitBase.r σ) (w^2*AtlasD6GammaSplitBase.B P.b M.b) (w*AtlasD6GammaSplitBase.G σ P.b M.b)
  (w^3*TT s H x C L v0 v1 v2) (w^2*UU s H x C L v0 v1 v2) (w*tau s H)=0
 nth_rw 1 [←mul_one w]
 rw [rawFirst_weighted,hz]
 funext i;simp
lemma rawFront_H_zero (s H x C L v0 v1 v2:K)(hH:H=0):
 rawFirst (rawFront s H x C L v0 v1 v2 0) (rawFront s H x C L v0 v1 v2 1) (rawFront s H x C L v0 v1 v2 2) (rawFront s H x C L v0 v1 v2 3) (rawFront s H x C L v0 v1 v2 4) (rawFront s H x C L v0 v1 v2 5) (rawFront s H x C L v0 v1 v2 6)=0:=by
 subst H
 have h0:rawFront s 0 x C L v0 v1 v2 0=0:=by simp [rawFront]
 have h1:rawFront s 0 x C L v0 v1 v2 1=0:=by simp [rawFront,rh,aa,W]
 have h2:rawFront s 0 x C L v0 v1 v2 2=0:=by simp [rawFront]
 have h3:rawFront s 0 x C L v0 v1 v2 3=0:=by simp [rawFront]
 have h4:rawFront s 0 x C L v0 v1 v2 4=0:=by simp [rawFront]
 have h5:rawFront s 0 x C L v0 v1 v2 5=0:=by simp [rawFront]
 rw [h0,h1,h2,h3,h4,h5]
 funext i
 simp [rawFirst,polar,cross,nA,nF,nU0,nU1,nK,Fin.sum_univ_succ]
theorem rawFront_L_nonzero_algclosed [IsAlgClosed K](s H x C L v0 v1 v2:K)(hL:L≠0)(hx:x^3=2*(s^6-H^6)):
 rawFirst (rawFront s H x C L v0 v1 v2 0) (rawFront s H x C L v0 v1 v2 1) (rawFront s H x C L v0 v1 v2 2) (rawFront s H x C L v0 v1 v2 3) (rawFront s H x C L v0 v1 v2 4) (rawFront s H x C L v0 v1 v2 5) (rawFront s H x C L v0 v1 v2 6)=0:=by
 by_cases hH:H=0
 · exact rawFront_H_zero _ _ _ _ _ _ _ _ hH
 by_cases hh:HH s H x C L v0 v1 v2=0
 · have h0:rawFront s H x C L v0 v1 v2 0=0:=by change H*HH s H x C L v0 v1 v2=0;rw [hh,mul_zero]
   have h6:rawFront s H x C L v0 v1 v2 6=0:=by change HH s H x C L v0 v1 v2*s=0;rw [hh,zero_mul]
   rw [h0,h6];exact AtlasD6GammaSplitAllField.zero_ends _ _ _ _ _
 have h0:s≠0 ∧ DD H x C≠0 ∧ gQ s H x C L v0 v1 v2≠0 ∧ II s H x C L v0 v1 v2≠0 ∧ BB H x C L≠0:=by
  simpa [HH,mul_ne_zero_iff, and_assoc] using hh
 obtain ⟨hs,hD,hg,hI,hB⟩:=h0
 have hr:rr H x C L≠0:=by
  have hW:=W_ne H hH
  unfold rr rh aa
  exact mul_ne_zero hD (mul_ne_zero (mul_ne_zero (by norm_num) hW) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hW) hL) hL))
 obtain ⟨J,hJ⟩:=IsAlgClosed.exists_pow_nat_eq (-rr H x C L) (by decide:0<2)
 have hJ0:J≠0:=by intro he;apply hr;rw [he,zero_pow (by decide:2≠0),eq_comm,neg_eq_zero] at hJ;exact hJ
 exact rawFront_conditional_zero _ _ _ _ _ _ _ _ _ hH hs hD hg hI hB hJ hJ0 hx
#print axioms rawFront_L_nonzero_algclosed
end AtlasD6GammaFrontFieldZero