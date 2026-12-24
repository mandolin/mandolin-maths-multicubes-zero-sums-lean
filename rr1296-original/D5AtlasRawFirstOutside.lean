import D5AtlasRawFirstD0
import D5AtlasRawFirstLocal
namespace D5AtlasRawFirstOutside
open D5AtlasRawAxes D5RayMove D5RayMoveOther D5RayOutsideFirst D5RayFirstAxisRoute D5RayToOrdered
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ZMod p
/-- Actual raw first outside-S result. Distinguishes two coprime
    newly selected factors, and retains the exact same Q. -/
theorem first_outside (x y w l z a b:K)
    (hC:x^3+y^3+w^3+l^3+z^3=0)
    (h2:(2:K)≠0)(hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)
    (hpair:a≠0∨b≠0)(hdisc:(x+y+w+l)^3+4*z^3≠0)
    (hSq:firstQ x y w l z a b 0+firstQ x y w l z a b 2=0→RaySquare (-4/3:K) (z/(x+y+w+l))):
    let P0:Fin 5→K:=![x,y,w,l,z]
    let Q:=rawFirst P0 a b
    let D:=rawD P0 a b
    (D=0→Q 0+Q 2≠0∧Q 1+Q 3≠0)∧
    (Q 0+Q 2=0→D≠0∧Q 1+Q 3≠0∧RaySquare (-4/3:K) (Q 4/(Q 1+Q 3)))∧
    (Q 0+Q 2≠0→Q 1+Q 3≠0∨Q 0-Q 2≠0):=by
  change let Q:=firstQ x y w l z a b;let D:=firstD x y w l a b; _
  let Q:=firstQ x y w l z a b
  let D:=firstD x y w l a b
  change (D=0→Q 0+Q 2≠0∧Q 1+Q 3≠0)∧
    (Q 0+Q 2=0→D≠0∧Q 1+Q 3≠0∧RaySquare (-4/3:K) (Q 4/(Q 1+Q 3)))∧
    (Q 0+Q 2≠0→Q 1+Q 3≠0∨Q 0-Q 2≠0)
  have H:D=0→Q 0+Q 2≠0∧Q 1+Q 3≠0:=fun h=>first_D_zero_BA_units x y w l z a b hu hv hs hK hpair h
  refine ⟨H,?_,?_⟩
  · intro hB
    have hd:D≠0:=fun E=>(H E).1 hB
    obtain ⟨hA,hR⟩:=first_B_zero_ratio x y w l z a b hd (by simpa only [add_assoc] using hs) hB
    exact ⟨hd,hA,by rw [show Q 4/(Q 1+Q 3)=z/(x+y+w+l) from hR];exact hSq hB⟩
  · intro hB
    by_cases E:D=0
    · exact Or.inl (H E).2
    · by_contra! Hbad
      have HP:=first_pair_sum x y w l z a b
      change Q 0+Q 2+(Q 1+Q 3)=D*(x+y+w+l) at HP
      rw [Hbad.1,add_zero] at HP
      have HZ:Q 4=D*z:=by simp [Q,D,firstQ]
      have HC:=first_cubic x y w l z a b hC
      change Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0 at HC
      have E1:Q 2=Q 0:=(sub_eq_zero.mp Hbad.2).symm
      have E2:Q 3= -Q 1:=eq_neg_of_add_eq_zero_right Hbad.1
      rw [E1,E2,HZ] at HC
      rw [E1] at HP
      have E3:2*Q 0=D*(x+y+w+l):=by linear_combination HP
      have E3c:=congrArg (fun v:K=>v^3) E3
      have HH:D^3*((x+y+w+l)^3+4*z^3)=0:=by linear_combination 4*HC-E3c
      exact mul_ne_zero (pow_ne_zero _ E) hdisc HH
#print axioms first_outside
end D5AtlasRawFirstOutside

