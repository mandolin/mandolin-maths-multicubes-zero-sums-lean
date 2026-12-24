import D5RayPhysicalResidue
import D5RaySelectionInterface
namespace D5RayOriginalMonic
open Polynomial D5ResidueCubic D5RayNormLattice D5RaySelectionInterface
variable {K:Type*}[Field K]
/-- Transport the actual unit square from the original nonmonic quotient
back into the monic quotient used by the earlier ray interfaces, at the
same finite field and same coefficient values. -/
theorem original_to_monic (h4:(4:K)≠0)(c s:K)
    (H:∃v:AdjoinRoot (C (4:K)*X^3+1),IsUnit v∧v^2=
      AdjoinRoot.mk (C (4:K)*X^3+1) (C c*(C s-X))):
    ∃v:AdjoinRoot (cub (-1/4:K)),IsUnit v∧v^2=
      AdjoinRoot.mk (cub (-1/4:K)) (C c*(C s-X)):=by
  have H4:(4:K)*(-1/4:K)= -1:=by field_simp
  have HD: (cub (-1/4:K))∣(C (4:K)*X^3+1:K[X]) := by
    refine ⟨C 4,?_⟩
    unfold cub
    have E:C (4:K)*C (-1/4:K)= -1:=by rw [←map_mul,H4,map_neg,map_one]
    calc
      _=C (4:K)*X^3-C (4:K)*C (-1/4:K):=by rw [E,sub_neg_eq_add]
      _=_:=by ring
  let f:=AdjoinRoot.map (RingHom.id K) (C (4:K)*X^3+1) (cub (-1/4:K)) (by simpa using HD)
  obtain ⟨v,hu,hv⟩:=H
  refine ⟨f v,hu.map f,?_⟩
  rw [←map_pow,hv]
  simp only [map_mul,map_sub,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  unfold f
  simp
set_option maxHeartbeats 1000000 in
theorem single_prime_interface (A B C a b sn sd:ℤ)(S:Finset ℕ)(p:ℕ)(hp:p.Prime)
    (hp2:¬p^2∣(G A B C a b).natAbs)
    (hUnique:∀q:ℕ,q.Prime→q∉S→q∣(G A B C a b).natAbs→q=p)
    (hSquare:letI:Fact p.Prime:=⟨hp⟩
      ∃v:AdjoinRoot (Polynomial.C (4:ZMod p)*X^3+1),IsUnit v∧v^2=
        AdjoinRoot.mk (Polynomial.C (4:ZMod p)*X^3+1) (Polynomial.C (-4/3:ZMod p)*(Polynomial.C ((sn:ZMod p)/(sd:ZMod p))-X)))
    (h4:letI:Fact p.Prime:=⟨hp⟩;(4:ZMod p)≠0):
    NewPrimeRay A B C a b sn sd S:=by
  intro q hq hS hG
  have heq:=hUnique q hq hS hG
  subst q
  letI : Fact p.Prime:=⟨hp⟩
  exact ⟨hp2,original_to_monic h4 _ _ hSquare⟩
#print axioms original_to_monic
#print axioms single_prime_interface
end D5RayOriginalMonic


