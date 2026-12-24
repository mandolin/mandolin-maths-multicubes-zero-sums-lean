import D5RaySelectionInterface
import D5RaySecondGlobalWitness
namespace D5RaySecondSelectedOutside
open D5RaySelectionInterface D5RayNormLattice D5RaySecondGlobalWitness D5RaySecondResidue D5RayMove D5RayToOrdered
variable {p:ℕ}[Fact p.Prime]

def A2 (Q:Fin 5→ℤ):ℤ:=Q 1+Q 3
def B2 (Q:Fin 5→ℤ):ℤ:=-(Q 0+Q 2)*(Q 0-Q 2)
def C2 (Q:Fin 5→ℤ):ℤ:=(Q 1+Q 4)*(Q 4+Q 3)*(Q 0+Q 2)
def sn2 (Q:Fin 5→ℤ):ℤ:=Q 1+Q 4+Q 3
def sd2 (Q:Fin 5→ℤ):ℤ:=Q 0+Q 2

theorem second_actual_form (Q:Fin 5→ℤ)(a k:ℤ):
    secondW Q a k 1+secondW Q a k 3=G (A2 Q) (B2 Q) (C2 Q) a k:=by
  rw [(second_actual_UV Q a k).2]
  simp [G,A2,B2,C2]
  ring

theorem outside_actual (Q:Fin 5→ℤ)(a k:ℤ)(S:Finset ℕ)(hp:p.Prime)(hS:p∉S)
    (hB:(Q 0:ZMod p)+Q 2≠0)(hv:(Q 1:ZMod p)+Q 4≠0)
    (hK:((Q 0:ZMod p)+Q 2)*((Q 0:ZMod p)-Q 2)^2+((Q 1:ZMod p)+Q 4)*((Q 1:ZMod p)-Q 4)^2≠0)
    (h3:(3:ZMod p)≠0)(h4:(4:ZMod p)≠0)
    (H:NewPrimeRay (A2 Q) (B2 Q) (C2 Q) a k (sn2 Q) (sd2 Q) S):
    SecondAt (fun i=>((secondW Q a k i:ℤ):ZMod p)):=by
  let q:Fin 5→ZMod p:=fun i=>Q i
  have E:=second_map (Int.castRingHom (ZMod p)) Q a k
  change (fun i=>((secondW Q a k i:ℤ):ZMod p))=secondW q (a:ZMod p) (k:ZMod p) at E
  rw [E]
  have hG (hg:secondW q (a:ZMod p) (k:ZMod p) 1+secondW q (a:ZMod p) (k:ZMod p) 3=0):
      p∣(G (A2 Q) (B2 Q) (C2 Q) a k).natAbs:=by
    have HH:=congrArg (Int.castRingHom (ZMod p)) (second_actual_form Q a k)
    rw [map_add] at HH
    change ((secondW Q a k 1:ℤ):ZMod p)+((secondW Q a k 3:ℤ):ZMod p)=_ at HH
    rw [congrFun E 1,congrFun E 3,hg] at HH
    have H0:(p:ℤ)∣G (A2 Q) (B2 Q) (C2 Q) a k:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 HH.symm
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr H0
  have hpair:(a:ZMod p)≠0∨(k:ZMod p)≠0:=by
    by_contra! Ha
    have hg:secondW q (a:ZMod p) (k:ZMod p) 1+secondW q (a:ZMod p) (k:ZMod p) 3=0:=by simp [Ha.1,Ha.2,secondW]
    exact (new_prime_center _ _ _ _ _ _ _ S H p hp hS (hG hg)).1.elim (fun h=>h Ha.1) (fun h=>h Ha.2)
  apply second_outside_residue q _ _ hB hv hK hpair h3 h4
  intro hg
  have HH:RaySquare (-4/3:ZMod p) (((sn2 Q:ℤ):ZMod p)/((sd2 Q:ℤ):ZMod p)):=(new_prime_center _ _ _ _ _ _ _ S H p hp hS (hG hg)).2
  simpa only [sn2,sd2,Int.cast_add,q] using HH
#print axioms second_actual_form
#print axioms outside_actual
end D5RaySecondSelectedOutside
