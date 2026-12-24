import D5RayOutsideFirst
import D5RayToOrdered
namespace D5RayFirstResidue
open Polynomial D5RayMove D5RayMoveOther D5RayFirstAxisRoute D5RayOutsideFirst D5RayToOrdered
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ZMod p

/-- The first preparation's two cases, stronger than manuscript
    when B vanishes: square test at all such primes. -/
def FirstAt (Q:Fin 5→K):Prop:=
    Good Q ∨ (Q 0+Q 2=0 ∧ Q 1+Q 3≠0 ∧ RaySquare (-4/3:K) (Q 4/(Q 1+Q 3)))

/-- Exhaustive outside-S first move. Ray prime condition only
    prescribed on actual G=0, with actual sigma of same P. -/
theorem outside_first (x y w l z a b:K)
    (hC:x^3+y^3+w^3+l^3+z^3=0)
    (h2:(2:K)≠0)(hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)
    (hpair:a≠0∨b≠0)
    (hdisc:(x+y+w+l)^3+4*z^3≠0)
    (hSq:firstQ x y w l z a b 0+firstQ x y w l z a b 2=0→
      RaySquare (-4/3:K) (z/(x+y+w+l))):
    FirstAt (firstQ x y w l z a b):=by
  by_cases H:firstD x y w l a b=0
  · exact Or.inl (Dzero_good x y w l z a b hu hv hs hK hpair H)
  by_cases HB:firstQ x y w l z a b 0+firstQ x y w l z a b 2=0
  · obtain ⟨hA,hR⟩:=first_B_zero_ratio x y w l z a b H (by simpa [add_assoc] using hs) HB
    refine Or.inr ⟨HB,hA,?_⟩
    change RaySquare (-4/3:K) (firstQ x y w l z a b 4/(firstQ x y w l z a b 1+firstQ x y w l z a b 3))
    rw [hR];exact hSq HB
  · exact Or.inl (regular_first_good x y w l z a b hC h2 H HB hdisc)
#print axioms outside_first
end D5RayFirstResidue
