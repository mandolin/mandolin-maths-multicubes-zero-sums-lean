import D5RaySelectionInterface
import D5RayFirstIntegerBox
namespace D5RayFirstSelectedOutside
open D5RaySelectionInterface D5RayNormLattice D5RayFirstGlobalWitness D5RayFirstResidue D5RayMove D5RayToOrdered
variable {p:ℕ}[Fact p.Prime]

def A1 (x y w:ℤ):ℤ:=(x+y)*(y+w)
def B1 (x y w l:ℤ):ℤ:=-((x+y)*(x-y)+(w+l)*(w-l))
def C1 (x w l:ℤ):ℤ:=(w+l)*(x+l)

theorem first_actual_form (x y w l z a b:ℤ):
    YInt x y w l z a b 0+YInt x y w l z a b 2=G (A1 x y w) (B1 x y w l) (C1 x w l) a b:=by
  simp [YInt,D5RayFirstGCDBox.Yscaled,G,A1,B1,C1]
  ring

theorem first_map (x y w l z a b:ℤ):
    (fun i=>(YInt x y w l z a b i:ZMod p))=firstQ (x:ZMod p) (y:ZMod p) (w:ZMod p) (l:ZMod p) (z:ZMod p) (a:ZMod p) (b:ZMod p):=by
  have H:=D5RayFirstGCDActual.map_scaled (Int.castRingHom (ZMod p)) (x+y) (w+l) x y w l z a b
  simp only [map_add] at H
  exact H

theorem outside_actual (x y w l z a b:ℤ)(S:Finset ℕ)(hp:p.Prime)(hS:p∉S)
    (hC:x^3+y^3+w^3+l^3+z^3=0)
    (h2:(2:ZMod p)≠0)
    (hu:(x:ZMod p)+y≠0)(hv:(w:ZMod p)+l≠0)(hs:(x:ZMod p)+y+((w:ZMod p)+l)≠0)
    (hK:((x:ZMod p)+y)*((x:ZMod p)-y)^2+((w:ZMod p)+l)*((w:ZMod p)-l)^2≠0)
    (hdisc:((x:ZMod p)+y+w+l)^3+4*(z:ZMod p)^3≠0)
    (H:NewPrimeRay (A1 x y w) (B1 x y w l) (C1 x w l) a b z (x+y+w+l) S):
    FirstAt (fun i=>(YInt x y w l z a b i:ZMod p)):=by
  rw [first_map]
  have hG (h0:firstQ (x:ZMod p) (y:ZMod p) (w:ZMod p) (l:ZMod p) (z:ZMod p) (a:ZMod p) (b:ZMod p) 0+
      firstQ (x:ZMod p) (y:ZMod p) (w:ZMod p) (l:ZMod p) (z:ZMod p) (a:ZMod p) (b:ZMod p) 2=0):
      p∣(G (A1 x y w) (B1 x y w l) (C1 x w l) a b).natAbs:=by
    have E:=congrArg (Int.castRingHom (ZMod p)) (first_actual_form x y w l z a b)
    rw [map_add] at E
    change (YInt x y w l z a b 0:ZMod p)+(YInt x y w l z a b 2:ZMod p)=_ at E
    rw [show (YInt x y w l z a b 0:ZMod p)=firstQ (x:ZMod p) (y:ZMod p) (w:ZMod p) (l:ZMod p) (z:ZMod p) (a:ZMod p) (b:ZMod p) 0 from congrFun (first_map (p:=p) x y w l z a b) 0,
      show (YInt x y w l z a b 2:ZMod p)=firstQ (x:ZMod p) (y:ZMod p) (w:ZMod p) (l:ZMod p) (z:ZMod p) (a:ZMod p) (b:ZMod p) 2 from congrFun (first_map (p:=p) x y w l z a b) 2,h0] at E
    have H0:((p:ℕ):ℤ)∣G (A1 x y w) (B1 x y w l) (C1 x w l) a b:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 E.symm
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr H0
  have hpair:(a:ZMod p)≠0∨(b:ZMod p)≠0:=by
    by_contra! Ha
    have E:firstQ (x:ZMod p) (y:ZMod p) (w:ZMod p) (l:ZMod p) (z:ZMod p) (a:ZMod p) (b:ZMod p) 0+
        firstQ (x:ZMod p) (y:ZMod p) (w:ZMod p) (l:ZMod p) (z:ZMod p) (a:ZMod p) (b:ZMod p) 2=0:=by simp [Ha.1,Ha.2,firstQ,firstD,firstJ]
    exact (new_prime_center _ _ _ _ _ _ _ S H p hp hS (hG E)).1.elim (fun h=>h Ha.1) (fun h=>h Ha.2)
  apply outside_first _ _ _ _ _ _ _ (by have E:=congrArg (Int.castRingHom (ZMod p)) hC; simp only [map_add,map_pow,map_zero] at E; exact E) h2 hu hv hs hK hpair hdisc
  intro hg
  have E:RaySquare (-4/3:ZMod p) ((z:ZMod p)/((x+y+w+l:ℤ):ZMod p)):=(new_prime_center _ _ _ _ _ _ _ S H p hp hS (hG hg)).2
  simpa only [Int.cast_add] using E
#print axioms first_actual_form
#print axioms first_map
#print axioms outside_actual
end D5RayFirstSelectedOutside
