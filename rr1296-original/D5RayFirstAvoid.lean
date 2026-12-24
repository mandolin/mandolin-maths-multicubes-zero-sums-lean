import D5RayMoveOther
namespace D5RayFirstAvoid
open D5RayMove D5RayMoveOther
variable {K:Type*}[Field K]
def secondK (Q:Fin 5→K):K:=(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2

/-- At either of the two D=0 geometric directions, all B,A,v'
    are nonzero. At least one has nonzero K' as well.
    This proves the actual polynomial avoidance nonidentity before
    selecting the infinitely many rays; it does not require rational D roots. -/
theorem first_geometric_good (x y w l z d:K)
    (hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)
    (h2:(2:K)≠0)(hD:firstD x y w l 1 d=0):
    ∃ b:K,(b=d∨b= -d)∧
      let Q:=firstQ x y w l z 1 b
      Q 0+Q 2≠0∧Q 1+Q 3≠0∧Q 1+Q 4≠0∧secondK Q≠0:=by
  have Hn:firstD x y w l 1 (-d)=0:=by simpa [firstD] using hD
  have hd:d≠0:=(first_D_zero_units (x+y) (w+l) (x-y) (w-l) 1 d hu hv hs hK (Or.inl one_ne_zero) hD).2.1
  have G (b:K)(h:firstD x y w l 1 b=0):
      let Q:=firstQ x y w l z 1 b
      Q 0+Q 2≠0∧Q 1+Q 3≠0∧Q 1+Q 4≠0∧
        secondK Q=(firstJ x y w l 1 b)^3*b*(1+b-b^2):=by
    have J:(firstJ x y w l 1 b)≠0:=(first_D_zero_units (x+y) (w+l) (x-y) (w-l) 1 b hu hv hs hK (Or.inl one_ne_zero) h).2.2.2.2
    obtain ⟨hB,hA⟩:=first_D_zero_BA_units x y w l z 1 b hu hv hs hK (Or.inl one_ne_zero) h
    refine ⟨hB,hA,?_,?_⟩
    · simpa [firstQ,h] using J
    · simp [secondK,firstQ,h];ring
  have Gd:=G d hD
  have Gn:=G (-d) Hn
  by_cases H:secondK (firstQ x y w l z 1 d)=0
  · refine ⟨-d,Or.inr rfl,Gn.1,Gn.2.1,Gn.2.2.1,?_⟩
    intro H'
    have J:(firstJ x y w l 1 d)≠0:=(first_D_zero_units (x+y) (w+l) (x-y) (w-l) 1 d hu hv hs hK (Or.inl one_ne_zero) hD).2.2.2.2
    have J':(firstJ x y w l 1 (-d))≠0:=(first_D_zero_units (x+y) (w+l) (x-y) (w-l) 1 (-d) hu hv hs hK (Or.inl one_ne_zero) Hn).2.2.2.2
    have E:1+d-d^2=0:=(mul_eq_zero.mp (Gd.2.2.2.symm.trans H)).resolve_left (mul_ne_zero (pow_ne_zero _ J) hd)
    have E':1+(-d)-(-d)^2=0:=(mul_eq_zero.mp (Gn.2.2.2.symm.trans H')).resolve_left (mul_ne_zero (pow_ne_zero _ J') (neg_ne_zero.mpr hd))
    have hh:2*d=0:=by linear_combination E-E'
    exact mul_ne_zero h2 hd hh
  · exact ⟨d,Or.inl rfl,Gd.1,Gd.2.1,Gd.2.2.1,H⟩
#print axioms first_geometric_good
end D5RayFirstAvoid
