import D5AtlasRawLineAuto
import D5AtlasRawSevenCoprime
namespace D5AtlasRawLineSeven
open Polynomial D5AtlasRawLineAuto D5AtlasRawSevenCoprime D5AtlasRawFiveCoprime
/-- One t simultaneously produces the actual last two integral
    line-polynomial evaluations, preserving all S3 full precision
    and their pairwise coprimality with the actual first five moduli.
    The integral line's Bezout identity and endpoints are conditions,
    not inferred from individual local existence. -/
theorem line_seven (S0 S3:Finset ℕ)(d:Fin 5→ℤ)(e:ℕ→ℕ)
    (D M gD gM F:ℤ[X])(R:ℤ)(hF:F≠0)(hR:R≠0)
    (hS:∀ p∈S3,p.Prime)(he:∀ p∈S3,1≤e p)
    (h5:pairwiseOutside S0 d)
    (hInc:∀ p:ℕ,p.Prime→p∉S0→(∃ i:Fin 5,p∣(d i).natAbs)→p∈S3)
    (hbez:gD*D+gM*M=C R)
    (hOld:∀ p:ℕ,p.Prime→p∉S0→p∈S3→
      eval₂ (Int.castRingHom (ZMod p)) 0 D≠0∧eval₂ (Int.castRingHom (ZMod p)) 0 M≠0)
    (hEnds:∀ p:ℕ,p.Prime→p∉S3→p∣R.natAbs→
      (eval₂ (Int.castRingHom (ZMod p)) 0 D≠0∨eval₂ (Int.castRingHom (ZMod p)) 0 M≠0)∨
      (eval₂ (Int.castRingHom (ZMod p)) 1 D≠0∨eval₂ (Int.castRingHom (ZMod p)) 1 M≠0)):
    ∃ t:ℕ,(∀ p∈S3,t≡0 [MOD p^e p])∧F.eval (t:ℤ)≠0∧
      pairwiseOutside7 S0 (seven d (D.eval (t:ℤ)) (M.eval (t:ℤ))):=by
  let f:Fin 2→ℤ[X]:=![D,M]
  let g:Fin 2→ℤ[X]:=![gD,gM]
  have Hbez:∑ i,g i*f i=C R:=by simpa [f,g,Fin.sum_univ_succ] using hbez
  have HE(p:ℕ)(hp:p.Prime)(hs:p∉S3)(hR:p∣R.natAbs):
      letI:Fact p.Prime:=⟨hp⟩
      (∃ i,eval₂ (Int.castRingHom (ZMod p)) 0 (f i)≠0)∨
      (∃ i,eval₂ (Int.castRingHom (ZMod p)) 1 (f i)≠0):=by
    rcases hEnds p hp hs hR with (HD|HM)|(HD|HM)
    · exact Or.inl ⟨0,HD⟩
    · exact Or.inl ⟨1,HM⟩
    · exact Or.inr ⟨0,HD⟩
    · exact Or.inr ⟨1,HM⟩
  obtain ⟨t,ht,hFt,hAll⟩:=line_auto S3 hS e he f g R F hF hR Hbez HE
  refine ⟨t,ht,hFt,seven_extend S0 S3 d _ _ h5 hInc ?_ ?_⟩
  · intro p hp hs hp3
    letI:Fact p.Prime:=⟨hp⟩
    have hP:p∣p^e p:=dvd_pow_self _ (by have :=he p hp3;omega)
    have ht0:(t:ZMod p)=0:=by
      have H: t≡0 [MOD p]:=(ht p hp3).of_dvd hP
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr H
    have E (G:ℤ[X]):((G.eval (t:ℤ):ℤ):ZMod p)=eval₂ (Int.castRingHom (ZMod p)) 0 G:=by
      change (Int.castRingHom (ZMod p)) (G.eval (t:ℤ))=_
      rw [←eval₂_at_apply (p:=G) (Int.castRingHom (ZMod p)) (t:ℤ)]
      change eval₂ (Int.castRingHom (ZMod p)) ((t:ℤ):ZMod p) G=_
      rw [Int.cast_natCast,ht0]
    exact ⟨fun Hd=>(hOld p hp hs hp3).1 (by rw [←E];exact (div_iff_zero _).mp Hd),
      fun Hm=>(hOld p hp hs hp3).2 (by rw [←E];exact (div_iff_zero _).mp Hm)⟩
  · intro p hp hs hp3 H
    letI:Fact p.Prime:=⟨hp⟩
    obtain ⟨i,Hi⟩:=hAll p hp hp3
    have E (G:ℤ[X]):((G.eval (t:ℤ):ℤ):ZMod p)=eval₂ (Int.castRingHom (ZMod p)) (t:ZMod p) G:=by
      change (Int.castRingHom (ZMod p)) (G.eval (t:ℤ))=_
      rw [←eval₂_at_apply (p:=G) (Int.castRingHom (ZMod p)) (t:ℤ)]
      change eval₂ (Int.castRingHom (ZMod p)) ((t:ℤ):ZMod p) G=_
      rw [Int.cast_natCast]
    fin_cases i
    · apply Hi;change eval₂ (Int.castRingHom (ZMod p)) (t:ZMod p) D=0
      rw [←E];exact (div_iff_zero _).mp H.1
    · apply Hi;change eval₂ (Int.castRingHom (ZMod p)) (t:ZMod p) M=0
      rw [←E];exact (div_iff_zero _).mp H.2
#print axioms line_seven
end D5AtlasRawLineSeven



