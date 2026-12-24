import D5RayFirstGuardSelect
namespace D5AtlasRawFirstExtraGuard
open Polynomial D5RayMove D5RayFirstAvoidPolynomial D5RayFirstAvoid D5RayFirstGuardSelect D5RayFirstGCDBox
noncomputable section
def extraP (x y w l z:ℚ):ℚ[X]:=
  let Q:=QP x y w l z
  Q 1+Q 4-Q 3

theorem extra_nonzero (x y w l z:ℚ)
    (hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0):extraP x y w l z≠0:=by
  let K:=AlgebraicClosure ℚ
  let f:ℚ→+*K:=algebraMap ℚ K
  have H (t:ℚ)(ht:t≠0):f t≠0:=fun h=>ht (f.injective (by simpa using h))
  have hu':f x+f y≠0:=by rw [←map_add];exact H _ hu
  have hv':f w+f l≠0:=by rw [←map_add];exact H _ hv
  have hs':(f x+f y)+(f w+f l)≠0:=by rw [←map_add,←map_add,←map_add];exact H _ hs
  have hK':(f x+f y)*(f x-f y)^2+(f w+f l)*(f w-f l)^2≠0:=by
    rw [←map_add,←map_sub,←map_pow,←map_mul,←map_add,←map_sub,←map_pow,←map_mul,←map_add]
    exact H _ hK
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-(f x+f y)/(f w+f l)) (n:=2) (by decide)
  have hD:firstD (f x) (f y) (f w) (f l) 1 d=0:=by
    simp only [firstD,one_pow,mul_one,hd];rw [mul_comm (f w+f l),div_mul_cancel₀ _ hv'];ring
  have C:=first_D_zero_units (f x+f y) (f w+f l) (f x-f y) (f w-f l) 1 d hu' hv' hs' hK' (Or.inl one_ne_zero)
    (by simpa [firstD] using hD)
  have J:firstJ (f x) (f y) (f w) (f l) 1 d≠0:=C.2.2.2.2
  have E0:firstQ (f x) (f y) (f w) (f l) (f z) 1 d 1+
        firstQ (f x) (f y) (f w) (f l) (f z) 1 d 4-
        firstQ (f x) (f y) (f w) (f l) (f z) 1 d 3=firstJ (f x) (f y) (f w) (f l) 1 d*(1-d):=by
    have H0:firstD (x:K) (y:K) (w:K) (l:K) 1 d=0:=by simpa [f] using hD
    simp [firstQ,H0] <;> ring
  intro E
  have E':=congrArg (eval₂ f d) E
  have EQ:=eval_QP (K:=K) x y w l z d
  simp only [extraP,eval₂_add,eval₂_sub,eval₂_zero] at E'
  rw [←EQ] at E0
  rw [E0] at E'
  exact (mul_ne_zero J C.2.2.2.1) E'

/-- Actual new guard shares the same generic sloping first center. -/
theorem finite_bad_with_extra (x y w l z:ℚ)
    (hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0):
    ∃ bad:Finset ℚ,∀ a b:ℚ,a≠0→b/a∉bad→
      let Q:=firstQ x y w l z a b
      firstD x y w l a b≠0∧Q 0+Q 2≠0∧Q 1+Q 3≠0∧Q 1+Q 4≠0∧secondK Q≠0∧Q 1+Q 4-Q 3≠0:=by
  obtain ⟨S,hS⟩:=finite_bad_ratios x y w l z hu hv hs hK
  let E:=extraP x y w l z
  have hE:E≠0:=extra_nonzero x y w l z hu hv hs hK
  refine ⟨S∪E.roots.toFinset,?_⟩
  intro a b ha hb
  have hn:=not_or.mp (by simpa only [Finset.mem_union] using hb)
  obtain ⟨hD,hB,hA,hv,hK⟩:=hS a b ha hn.1
  refine ⟨hD,hB,hA,hv,hK,?_⟩
  have hEval:eval (b/a) E≠0:=fun H=>hn.2 (Multiset.mem_toFinset.mpr ((mem_roots hE).mpr H))
  have hQ (i:Fin 5):firstQ x y w l z a b i=a^2*eval (b/a) (QP x y w l z i):=by
    fin_cases i <;> simp [firstQ,firstD,firstJ,QP,Yscaled] <;> field_simp <;> ring
  rw [hQ,hQ,hQ,←mul_add,←mul_sub]
  exact mul_ne_zero (pow_ne_zero _ ha) (by simpa [E,extraP,eval_add,eval_sub] using hEval)
#print axioms extra_nonzero
#print axioms finite_bad_with_extra
end
end D5AtlasRawFirstExtraGuard

