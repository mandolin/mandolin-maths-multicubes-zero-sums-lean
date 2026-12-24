import D5RayNormLattice
import D5RaySquareSources
namespace D5RaySelectionInterface
open Polynomial D5RayNormLattice D5ResidueCubic D5RaySquareSources
/-- Outside the finite bad-prime set selected by the original ray theorem,
    every new prime of the actual binary form occurs to exponent one
    and has the actual full cubic-quotient unit square. -/
def NewPrimeRay (A B C a b sn sd:ℤ)(S:Finset ℕ):Prop:=
  ∀ p:ℕ,∀ hp:p.Prime,p∉S→p∣(G A B C a b).natAbs→
    letI:Fact p.Prime:=⟨hp⟩
    ¬p^2∣(G A B C a b).natAbs ∧
    ∃ r:AdjoinRoot (cub (-1/4:ZMod p)),IsUnit r∧
      r^2=AdjoinRoot.mk (cub (-1/4:ZMod p))
        (Polynomial.C (-4/3:ZMod p)*(Polynomial.C ((sn:ZMod p)/(sd:ZMod p))-X))

/-- Explicit unproved deep input: the actual §40 fiveray theorem,
    not a new axiom; applications must supply its proof.
    Exact local box and forbidden ratio requirements are explicit. -/
def FiveRaySelectionLaw :Prop:=
  ∀ (A B C sn sd:ℤ)(S:Finset ℕ)(e:ℕ→ℕ)(ar br:ℕ→ℤ)
    (bad:Finset ℚ),
    A≠0→B^2-4*A*C≠0→sd≠0→
    (∃ t:ℚ,t≠0∧(-4/3:ℚ)^3*(((sn:ℚ)/sd)^3+1/4)=
        ((B^2-4*A*C:ℤ):ℚ)*t^2)→
    (∀ p∈S,p.Prime)→
    (∀ p:ℕ,p.Prime→p∣(6*A*(B^2-4*A*C)*sd).natAbs→p∈S)→
    (∀ p:ℕ,p.Prime→let N:=(-4/3:ℚ)^3*(((sn:ℚ)/sd)^3+1/4);p∣N.num.natAbs∨p∣N.den→p∈S)→
    ∃ a b:ℤ,a≠0∧G A B C a b≠0∧((b:ℚ)/a)∉bad∧
      (∀ p∈S,((p^e p:ℕ):ℤ)∣a-ar p)∧
      (∀ p∈S,((p^e p:ℕ):ℤ)∣b-br p)∧NewPrimeRay A B C a b sn sd S

theorem no_common_center_of_squarefree (A B C a b:ℤ)(p:ℕ)[Fact p.Prime]
    (h:¬p^2∣(G A B C a b).natAbs):
    (a:ZMod p)≠0∨(b:ZMod p)≠0:=by
  by_contra! H
  have HA:(p:ℤ)∣a:=(ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 H.1
  have HB:(p:ℤ)∣b:=(ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 H.2
  obtain ⟨a',ha⟩:=HA
  obtain ⟨b',hb⟩:=HB
  have E:G A B C a b=(p:ℤ)^2*G A B C a' b':=by rw [ha,hb];unfold G;ring
  apply h
  rw [E,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact dvd_mul_right _ _

theorem new_prime_center (A B C a b sn sd:ℤ)(S:Finset ℕ)(H:NewPrimeRay A B C a b sn sd S)
    (p:ℕ)(hp:p.Prime)(hS:p∉S):
    letI:Fact p.Prime:=⟨hp⟩
    p∣(G A B C a b).natAbs→
      ((a:ZMod p)≠0∨(b:ZMod p)≠0)∧D5RayToOrdered.RaySquare (-4/3:ZMod p) ((sn:ZMod p)/(sd:ZMod p)):=by
  letI:Fact p.Prime:=⟨hp⟩
  intro hg
  obtain ⟨hSq,hR⟩:=H p hp hS hg
  exact ⟨no_common_center_of_squarefree A B C a b p hSq,full_ray_to_test _ _ hR⟩
#print axioms no_common_center_of_squarefree
#print axioms new_prime_center
end D5RaySelectionInterface
