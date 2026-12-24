import D5RayNormLattice
namespace D5RayPrimeIdealNorm
open scoped NumberField
open NumberField D5RayIntegralLattice D5RayNormLattice
variable (D:ℤ) [Fact (∀ r:ℚ,r^2≠(D:ℚ)+0*r)]
local instance : NumberField (E D) where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance

/-- Connect the actual integer-ring principal ideal norm to the
    original binary form, not just a rational polynomial identity. -/
theorem principal_absNorm (A B C a b:ℤ)(hD:D=B^2-4*A*C)
    (w:𝓞 (E D))(hw:(w:E D)=W D A B a b):
    Ideal.absNorm (Ideal.span ({w}:Set (𝓞 (E D))))=(4*A*G A B C a b).natAbs:=by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  have H:=Algebra.coe_norm_int w
  rw [hw,Algebra.norm_apply] at H
  change (Algebra.norm ℤ w:ℚ)=(DistribSMul.toLinearMap ℚ (E D) (W D A B a b)).det at H
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm,actual_norm D A B C a b hD] at H
  exact_mod_cast H

/-- The actual selected ray prime ideal with absolute norm ℓ and
    old factor supported on S supplies precisely its single new
    rational prime divisor in G. -/
theorem selected_ideal (A B C a b:ℤ)(hD:D=B^2-4*A*C)
    (w:𝓞 (E D))(hw:(w:E D)=W D A B a b)
    (I L:Ideal (𝓞 (E D)))(hI:Ideal.span ({w}:Set (𝓞 (E D)))=I*L)
    (p:ℕ)(hp:p.Prime)(hL:L.absNorm=p)(hIp:¬p∣I.absNorm)
    (hA:¬p∣(4*A:ℤ).natAbs):
    p∣(G A B C a b).natAbs ∧ ¬p^2∣(G A B C a b).natAbs:=by
  have H:=principal_absNorm D A B C a b hD w hw
  rw [hI,map_mul,hL,Int.natAbs_mul] at H
  have hv:p∣(4*A:ℤ).natAbs*(G A B C a b).natAbs:=by rw [←H];exact dvd_mul_left _ _
  refine ⟨(hp.dvd_mul.mp hv).resolve_left hA,?_⟩
  intro H2
  have HC:p^2∣I.absNorm*p:=by rw [H];exact dvd_mul_of_dvd_right H2 _
  have HC':p∣I.absNorm:=by
    rw [pow_two] at HC
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos HC
  exact hIp HC'

theorem no_other_prime (A B C a b:ℤ)(hD:D=B^2-4*A*C)
    (w:𝓞 (E D))(hw:(w:E D)=W D A B a b)
    (I L:Ideal (𝓞 (E D)))(hI:Ideal.span ({w}:Set (𝓞 (E D)))=I*L)
    (p q:ℕ)(hq:q.Prime)(hp:p.Prime)(hL:L.absNorm=p)
    (hIq:¬q∣I.absNorm)(hqp:q≠p):
    ¬q∣(G A B C a b).natAbs:=by
  intro Hq
  have H:=principal_absNorm D A B C a b hD w hw
  rw [hI,map_mul,hL,Int.natAbs_mul] at H
  have hv:q∣I.absNorm*p:=by rw [H];exact dvd_mul_of_dvd_right Hq _
  exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 ((hq.dvd_mul.mp hv).resolve_left hIq))
#print axioms principal_absNorm
#print axioms selected_ideal
#print axioms no_other_prime
end D5RayPrimeIdealNorm
