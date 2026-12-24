import RR1296D4B2ActualNormSign
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Coprime.Lemmas
namespace RR1296D4B2PrimitiveBarRow
open Module
variable {A : Type*} [CommRing A]
theorem norm_bar_degree6 (B : Basis (Fin 6) ℤ A) (r : ℕ) (hr : r.Prime) (x bar : A)
    (hprod : x*bar=(r:A)) (hx : Algebra.norm ℤ x=(r:ℤ)) : Algebra.norm ℤ bar=(r:ℤ)^5 := by
  letI := Module.Free.of_basis B
  letI := Module.Finite.of_basis B
  have hRank : Module.finrank ℤ A=6 := by rw [Module.finrank_eq_card_basis B,Fintype.card_fin]
  have H := congrArg (Algebra.norm ℤ) hprod
  rw [map_mul,hx,Algebra.norm_natCast,hRank] at H
  exact mul_left_cancel₀ (show (r:ℤ)≠0 by exact_mod_cast hr.ne_zero) (H.trans (by ring))
theorem bar_coeff_not_all_divisible_by_prime (B : Basis (Fin 6) ℤ A) (r : ℕ) (hr : r.Prime) (x bar : A)
    (hprod : x*bar=(r:A)) (hx : Algebra.norm ℤ x=(r:ℤ)) (p : ℕ) (hp : p.Prime) :
    ¬∀ i, (p:ℤ)∣B.repr bar i := by
  intro H
  choose z hz using H
  let y := B.equivFun.symm z
  have hbar : bar=(p:ℤ)•y := by
    apply B.equivFun.injective
    rw [map_smul]
    ext i
    rw [Pi.smul_apply,show B.equivFun y=z by exact B.equivFun.apply_symm_apply z]
    simpa [Basis.equivFun_apply,zsmul_eq_mul] using hz i
  letI := Module.Free.of_basis B
  letI := Module.Finite.of_basis B
  have hRank : Module.finrank ℤ A=6 := by rw [Module.finrank_eq_card_basis B,Fintype.card_fin]
  have E := norm_bar_degree6 B r hr x bar hprod hx
  rw [hbar,Algebra.smul_def,map_mul,Algebra.norm_algebraMap,hRank] at E
  have hd : (p^6:ℕ)∣r^5 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨Algebra.norm ℤ y,E.symm⟩
  have hpr : p∣r := hp.dvd_of_dvd_pow ((dvd_pow_self _ (by decide : 6≠0)).trans hd)
  have heq : p=r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
  subst p
  have hf := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp hd
  omega
theorem actual_primitive_bar_Bezout_row (B : Basis (Fin 6) ℤ A) (r : ℕ) (hr : r.Prime) (x bar : A)
    (hprod : x*bar=(r:A)) (hx : Algebra.norm ℤ x=(r:ℤ)) : ∃ phi : Fin 6→ℤ, ∑ i,phi i*B.repr bar i=1 := by
  let c : Fin 6→ℤ := fun i=>B.repr bar i
  let I : Ideal ℤ := Ideal.span (Set.range c)
  let d := Submodule.IsPrincipal.generator I
  have hd : Ideal.span ({d}:Set ℤ)=I := Submodule.IsPrincipal.span_singleton_generator I
  have hTop : I=⊤ := by
    by_contra hTop
    have hD : d.natAbs≠1 := by
      intro H
      have E : d=1∨d= -1 := by omega
      rcases E with E|E <;> rw [←hd,E] at hTop <;> simp at hTop
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hD
    have hpd' : (p:ℤ)∣d := Int.natCast_dvd.mpr hpd
    apply bar_coeff_not_all_divisible_by_prime B r hr x bar hprod hx p hp
    intro i
    have H : c i∈I := Ideal.subset_span ⟨i,rfl⟩
    rw [←hd] at H
    exact hpd'.trans (Ideal.mem_span_singleton.mp H)
  have H1 : (1:ℤ)∈I := by rw [hTop]; trivial
  obtain ⟨phi,hphi⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp H1
  exact ⟨phi,by simpa [c,smul_eq_mul] using hphi⟩
#print axioms actual_primitive_bar_Bezout_row
#print axioms norm_bar_degree6
#print axioms bar_coeff_not_all_divisible_by_prime
end RR1296D4B2PrimitiveBarRow

