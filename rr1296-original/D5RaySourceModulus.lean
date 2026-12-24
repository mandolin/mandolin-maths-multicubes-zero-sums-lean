import D5RaySplitFinish
namespace D5RaySourceModulus
open D5RayIntegerCoset
theorem prime_dvd_four_six (p:ℕ)(hp:p.Prime)(h:p∣4):p∣6:=by
  have H:p∣2^2:=(by norm_num : (4:ℕ)=2^2) ▸ h
  have hp2:p∣2:=hp.dvd_of_dvd_pow H
  exact hp2.trans (by decide)
theorem base_support (A D sd:ℤ)(S:Finset ℕ)
    (hBase:∀p:ℕ,p.Prime→p∣(6*A*D*sd).natAbs→p∈S)(p:ℕ)(hp:p.Prime):
    (p∣(4*A).natAbs→p∈S)∧(p∣3→p∈S)∧(p∣sd.natAbs→p∈S)∧(p∣D.natAbs→p∈S):=by
  have H (h:p∣(6*A*D*sd).natAbs):p∈S:=hBase p hp h
  simp only [Int.natAbs_mul] at H
  change (p∣6*A.natAbs*D.natAbs*sd.natAbs→p∈S) at H
  refine ⟨?_,?_,?_,?_⟩
  · intro H4
    simp only [Int.natAbs_mul] at H4
    change p∣4*A.natAbs at H4
    rcases hp.dvd_mul.mp H4 with H4|HA
    · exact H ((dvd_mul_of_dvd_left (prime_dvd_four_six p hp H4) _).trans (dvd_mul_right _ _)|>.trans (dvd_mul_right _ _))
    · exact H ((dvd_mul_of_dvd_right HA 6).trans (dvd_mul_right _ _)|>.trans (dvd_mul_right _ _))
  · intro h
    exact H (((h.trans (by decide:3∣6)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)|>.trans (dvd_mul_right _ _))
  · exact fun h=>H (dvd_mul_of_dvd_right h _)
  · intro h
    exact H ((dvd_mul_of_dvd_right h _).trans (dvd_mul_right _ _))
theorem nonsplit_modulus_supported (A D sd:ℤ)(S:Finset ℕ)(e:ℕ→ℕ)
    (hS:∀p∈S,p.Prime)
    (hBase:∀p:ℕ,p.Prime→p∣(6*A*D*sd).natAbs→p∈S)
    (p:ℕ)(hp:p.Prime)(H:p∣(4*A*D*(modulus S e:ℤ)).natAbs):p∈S:=by
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at H
  have H0:=base_support A D sd S hBase p hp
  rcases hp.dvd_mul.mp H with H|H
  · rcases hp.dvd_mul.mp H with H|H
    · exact H0.1 (by simpa [Int.natAbs_mul] using H)
    · exact H0.2.2.2 H
  · exact modulus_support S e hS p hp H
theorem split_modulus_supported (A D s sd:ℤ)(hs:D=s^2)(S:Finset ℕ)(e:ℕ→ℕ)
    (hS:∀p∈S,p.Prime)
    (hBase:∀p:ℕ,p.Prime→p∣(6*A*D*sd).natAbs→p∈S)
    (p:ℕ)(hp:p.Prime)(H:p∣(4*A*s*(modulus S e:ℤ)).natAbs):p∈S:=by
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at H
  have H0:=base_support A D sd S hBase p hp
  rcases hp.dvd_mul.mp H with H|H
  · rcases hp.dvd_mul.mp H with H|H
    · exact H0.1 (by simpa [Int.natAbs_mul] using H)
    · apply H0.2.2.2
      rw [hs,Int.natAbs_pow]
      exact H.trans (dvd_pow_self _ (by decide:2≠0))
  · exact modulus_support S e hS p hp H
theorem outside_source_denominators (A D sd:ℤ)(S:Finset ℕ)
    (hBase:∀p:ℕ,p.Prime→p∣(6*A*D*sd).natAbs→p∈S)(p:ℕ)(hp:p.Prime)(hS:p∉S):
    (¬p∣(4*A).natAbs)∧(¬(p:ℤ)∣3)∧(¬(p:ℤ)∣sd):=by
  have H:=base_support A D sd S hBase p hp
  refine ⟨fun h=>hS (H.1 h),?_,?_⟩
  · intro h;apply hS;apply H.2.1;exact_mod_cast h
  · intro h;apply hS;apply H.2.2.1;exact_mod_cast (Int.natAbs_dvd_natAbs.mpr h)
#print axioms base_support
#print axioms nonsplit_modulus_supported
#print axioms split_modulus_supported
#print axioms outside_source_denominators
end D5RaySourceModulus
