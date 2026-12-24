import RR1296D4B2AllPrimeTarget
namespace RR1296D4B2TargetLattice
open Polynomial RR1296D4B2ActualTargetInterpolation RR1296D4B2ActualMonicTarget RR1296D4B2ActualTargetModulo RR1296D4B2AllPrimeTarget
noncomputable def integerTargetLattice (n : ℕ) (t y : ℤ) (h : ℤ[X]) : ℤ[X] := targetSeed n t y+C (n:ℤ)*h
theorem lattice_same_map_at_divisor (n p : ℕ) (hpn : p∣n) (t y : ℤ) (h : ℤ[X]) :
    (integerTargetLattice n t y h).map (Int.castRingHom (ZMod p))=(targetSeed n t y).map (Int.castRingHom (ZMod p)) := by
  have hn : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
  have E : (n:(ZMod p)[X])=0 := by
    change C (n:ZMod p)=0
    rw [hn,map_zero]
  simp [integerTargetLattice,E]
theorem target_lattice_monic_degree (n : ℕ) (t y : ℤ) (h : ℤ[X]) (hd : h.natDegree<11) :
    (integerTargetLattice n t y h).Monic ∧ (integerTargetLattice n t y h).natDegree=11 := by
  have H := actual_targetSeed_monic_degree n t y
  let r : ℤ[X] := C (n:ℤ)*h
  have hrd : r.natDegree≤h.natDegree := by unfold r; apply natDegree_mul_le.trans; simp
  have hh : r.natDegree < (targetSeed n t y).natDegree := by rw [H.2]; omega
  have he : r.degree < (targetSeed n t y).degree := by
    rw [degree_eq_natDegree H.1.ne_zero,H.2]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show r.natDegree<11 by omega))
  unfold integerTargetLattice
  exact ⟨H.1.add_of_left he, (natDegree_add_eq_left_of_natDegree_lt hh).trans H.2⟩
theorem original_target_integer_lifts (n : ℕ) (hn : 0<n) (H S Z : ℤ) (hc : IsCoprime (n:ℤ) (6*H))
    (he : (4:ZMod n)*(Z:ZMod n)^3-(S:ZMod n)^6+(H:ZMod n)^6=0) :
    ∃ t y : ℤ, (S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)) ∧
      (Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n) ∧
      (y:ZMod n)^3=(targetP : (ZMod n)[X]).eval (t:ZMod n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t,y,ht,hy,hP⟩ := actual_ZMod_target_normalizes n H S Z hc he
  exact ⟨(t.val:ℤ),(y.val:ℤ),by simpa using ht,by simpa using hy,by simpa using hP⟩
theorem actual_target_same_lattice_all_primes (n : ℕ) (hn : 0<n) (H S Z : ℤ) (hc : IsCoprime (n:ℤ) (6*H))
    (he : (4:ZMod n)*(Z:ZMod n)^3-(S:ZMod n)^6+(H:ZMod n)^6=0) :
    ∃ t y : ℤ, (S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)) ∧
      (Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n) ∧
      ∀ h : ℤ[X], h.natDegree<11 →
       ((integerTargetLattice n t y h).Monic ∧ (integerTargetLattice n t y h).natDegree=11) ∧
       ((integerTargetLattice n t y h).map (Int.castRingHom (ZMod n))).eval (t:ZMod n)=(y:ZMod n) ∧
       ∀ (p : ℕ) [Fact p.Prime], p∣n → 3<p →
         let g := (integerTargetLattice n t y h).map (Int.castRingHom (ZMod p))
         (g^3-targetP).eval (t:ZMod p)=0 ∧ (g^3-targetP).derivative.eval (t:ZMod p)≠0 := by
  obtain ⟨t,y,ht,hy,hP⟩ := original_target_integer_lifts n hn H S Z hc he
  refine ⟨t,y,ht,hy,fun h hd => ⟨target_lattice_monic_degree n t y h hd,?_,?_⟩⟩
  · rw [lattice_same_map_at_divisor n n (dvd_refl n),targetSeed_value_same_modulus]
  · intro p _ hpn hp3
    dsimp only
    rw [lattice_same_map_at_divisor n p hpn]
    exact targetSeed_all_primes n hn t y hP p hpn hp3
#print axioms actual_target_same_lattice_all_primes
end RR1296D4B2TargetLattice

