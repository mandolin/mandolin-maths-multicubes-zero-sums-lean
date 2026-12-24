import D5RayActualGroup
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.NormTrace
namespace D5RayQuadraticCubicIrred
open Polynomial D5RayActualGroup D5RayActualProduct D5RaySigned D5RayOrbit
variable {E:Type*}[Field E][CharZero E][Algebra ℚ E][FiniteDimensional ℚ E]
/-- The original cubic has no root over Q or any quadratic field,
proved by the actual norm to Q and 2-adic valuation of rational
numbers. No assumption of a disjoint cubic field is used. -/
theorem no_root (hdim:Module.finrank ℚ E=1∨Module.finrank ℚ E=2)(x:E):
    x^3≠ -1/4:=by
  intro h
  have H:(-2*x)^3=(2:E):=by calc
    _=(-2:E)^3*x^3:=by ring
    _=_:=by rw [h];norm_num
  have E0:=congrArg (Algebra.norm ℚ) H
  rw [map_pow] at E0
  rw [←show algebraMap ℚ E (2:ℚ)=(2:E) from map_ofNat _ _] at E0
  rw [Algebra.norm_algebraMap] at E0
  letI : Fact (Nat.Prime 2):=⟨by decide⟩
  have V:=congrArg (padicValRat 2) E0
  rw [padicValRat.pow,padicValRat.pow] at V
  have HV:padicValRat 2 (2:ℚ)=1:=by simpa using (padicValRat.self (p:=2) (by decide))
  rw [HV] at V
  rcases hdim with hdim|hdim <;> rw [hdim] at V <;> norm_num at V <;> omega
theorem cubic_irred (hdim:Module.finrank ℚ E=1∨Module.finrank ℚ E=2):
    Irreducible (X^3+C (1/4:E):E[X]):=by
  let P:E[X]:=X^3+C (1/4:E)
  have hm:P.Monic:=by unfold P;exact monic_X_pow_add_C _ (by decide)
  have hd:P.natDegree=3:=by unfold P;compute_degree!
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2
  apply Multiset.eq_zero_of_forall_notMem
  intro x H
  have E0:eval x P=0:=(mem_roots hm.ne_zero).1 H
  simp [P] at E0
  apply no_root hdim x
  linear_combination E0
variable {K:Type*}[Field K][CharZero K][Algebra E K]
/-- Actual normal splitting field automorphisms transitively permute
the actual three roots, using irreducibility over the prescribed E. -/
theorem actual_transitive [Normal E K](hdim:Module.finrank ℚ E=1∨Module.finrank ℚ E=2)
    (τ:Fin 3→K)(hroot:∀i,(τ i)^3= -1/4):
    ∀ i j:Fin 3,∃g:Aut E K,g (τ i)=τ j:=by
  let P:E[X]:=X^3+C (1/4:E)
  have hm:P.Monic:=by unfold P;exact monic_X_pow_add_C _ (by decide)
  have hI:Irreducible P:=cubic_irred hdim
  have hEv(i:Fin 3):aeval (τ i) P=0:=by
    simp [P,hroot i,map_div₀,map_ofNat,div_eq_mul_inv]
  have H(i:Fin 3):P=minpoly E (τ i):=minpoly.eq_of_irreducible_of_monic hI (hEv i) hm
  intro i j
  have E0:IsConjRoot E (τ j) (τ i):=(H j).symm.trans (H i)
  exact E0.exists_algEquiv
/-- Actual source square-class witness, root list and normal field
give a permissible automorphism in EVERY abelian fiber. E is the
same degree-one/two field containing the designated square root Δ.
Only the later actual class-field/prime-existence premise remains. -/
noncomputable def dataOf (τ ρ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(c s D t r:E)(hc:c≠0)(hD:D≠0)(ht:t≠0)
    (hρ:∀i,(ρ i)^2=(algebraMap E K c)*(algebraMap E K s-τ i))
    (hsq:c^3*(s^3+1/4)=D*t^2)(hr:r^2=D):Data E K where
  tau:=τ
  rho:=ρ
  tau_inj:=hτ
  tau_root:=hroot
  c:=c
  s:=s
  c_ne:=hc
  rho_sq:=hρ
  rho_ne:=rho_nonzero τ ρ hτ hroot c s D t r hD ht hρ hsq hr
  prod_fixed:=product_fixed τ ρ hτ hroot c s D t r hρ hsq hr
theorem source_actual_fiber [Normal E K](hdim:Module.finrank ℚ E=1∨Module.finrank ℚ E=2)
    (τ ρ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(c s D t r:E)(hc:c≠0)(hD:D≠0)(ht:t≠0)
    (hρ:∀i,(ρ i)^2=(algebraMap E K c)*(algebraMap E K s-τ i))
    (hsq:c^3*(s^3+1/4)=D*t^2)(hr:r^2=D)
    {A:Type*}[CommGroup A](f:Aut E K→*A)(g:Aut E K):
    let d:=dataOf τ ρ hτ hroot c s D t r hc hD ht hρ hsq hr
    ∃ k:Aut E K,f k=f g∧admissible (encode d k)∧
      ∀ i,iterHom k.toRingHom (orbitLen (encode d k) i) (ρ i)=ρ i:=by
  let d:=dataOf τ ρ hτ hroot c s D t r hc hD ht hρ hsq hr
  have hT:∀ i j:Fin 3,∃g:Aut E K,g (d.tau i)=d.tau j:=actual_transitive hdim τ hroot
  obtain ⟨h,hh⟩:=transitive_threecycle d hT
  exact actual_abelian_fiber d f g h hh
#print axioms no_root
#print axioms cubic_irred
#print axioms actual_transitive
#print axioms source_actual_fiber
end D5RayQuadraticCubicIrred



