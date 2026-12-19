import Multicubes.RR1296NormalForm
namespace Multicubes
noncomputable def rrSix (a b c d e f : ℤ) : RRIntegralRing :=
  a + b * rrU + c * rrU^2 + d * rrI + e * rrU * rrI + f * rrU^2 * rrI

theorem rrSix_add (a b c d e f A B C D E F : ℤ) :
    rrSix a b c d e f + rrSix A B C D E F =
      rrSix (a+A) (b+B) (c+C) (d+D) (e+E) (f+F) := by
  simp only [rrSix, Int.cast_add]
  ring

theorem rrSix_mul_u (a b c d e f : ℤ) :
    rrSix a b c d e f * rrU = rrSix (2*c) a b (2*f) d e := by
  simp only [rrSix, Int.cast_mul, Int.cast_ofNat]
  linear_combination (c : RRIntegralRing) * rrU_cube +
    (f : RRIntegralRing) * rrI * rrU_cube

theorem rrSix_mul_i (a b c d e f : ℤ) :
    rrSix a b c d e f * rrI = rrSix (-d) (-e) (-f) a b c := by
  simp only [rrSix, Int.cast_neg]
  linear_combination ((d : RRIntegralRing) + e * rrU + f * rrU^2) * rrI_square

theorem rrSix_surjective (x : RRIntegralRing) :
    ∃ a b c d e f : ℤ, x = rrSix a b c d e f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a,0,0,0,0,0,?_⟩
    simp [rrSix]
  | add p q hp hq =>
    obtain ⟨a,b,c,d,e,f,ha⟩ := hp
    obtain ⟨A,B,C,D,E,F,hb⟩ := hq
    exact ⟨a+A,b+B,c+C,d+D,e+E,f+F,by rw [map_add,ha,hb,rrSix_add]⟩
  | mul_X p j hp =>
    obtain ⟨a,b,c,d,e,f,ha⟩ := hp
    fin_cases j
    · refine ⟨2*c,a,b,2*f,d,e,?_⟩
      rw [map_mul,ha]
      exact rrSix_mul_u a b c d e f
    · refine ⟨-d,-e,-f,a,b,c,?_⟩
      rw [map_mul,ha]
      exact rrSix_mul_i a b c d e f

/-- A target separating the six normal-form coefficients is faithful. -/
theorem rrTargetMap_injective_of_six {K : Type*} [CommRing K]
    (u i : K) (hu : u^3 = 2) (hi : i^2 = -1)
    (h : ∀ a b c d e f : ℤ,
      rrTargetMap u i hu hi (rrSix a b c d e f) = 0 →
      rrSix a b c d e f = 0) :
    Function.Injective (rrTargetMap u i hu hi) := by
  intro x y hxy
  obtain ⟨a,b,c,d,e,f,hs⟩ := rrSix_surjective (x - y)
  have hz : rrTargetMap u i hu hi (rrSix a b c d e f) = 0 := by
    rw [← hs, map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hs.trans (h a b c d e f hz))


theorem rrTargetMap_six_explicit {K : Type*} [CommRing K]
    (u i : K) (hu : u^3 = 2) (hi : i^2 = -1)
    (a b c d e f : ℤ) :
    rrTargetMap u i hu hi (rrSix a b c d e f) =
      (a : K) + b * u + c * u^2 + d * i + e * u * i + f * u^2 * i := by
  simp [rrSix, rrU, rrI, rrTargetMap_mk, rrTargetEval]

theorem rrTargetMap_injective_of_coefficients {K : Type*} [CommRing K]
    (u i : K) (hu : u^3 = 2) (hi : i^2 = -1)
    (h : ∀ a b c d e f : ℤ,
      (a : K) + b * u + c * u^2 + d * i + e * u * i + f * u^2 * i = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) :
    Function.Injective (rrTargetMap u i hu hi) := by
  apply rrTargetMap_injective_of_six
  intro a b c d e f hz
  rw [rrTargetMap_six_explicit] at hz
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h a b c d e f hz
  simp [rrSix, ha, hb, hc, hd, he, hf]


/-- Separate the imaginary coefficients using a conjugation fixing the real generator. -/
theorem rrSix_split_conjugate {K : Type*} [Field K] [CharZero K]
    (u i : K) (hi : i^2 = -1) (σ : K →+* K)
    (huσ : σ u = u) (hiσ : σ i = -i)
    (a b c d e f : ℤ)
    (h : (a : K) + b*u + c*u^2 + d*i + e*u*i + f*u^2*i = 0) :
    (a : K) + b*u + c*u^2 = 0 ∧ (d : K) + e*u + f*u^2 = 0 := by
  have hc := congrArg σ h
  simp only [map_add, map_mul, map_pow, map_intCast, map_zero, huσ, hiσ] at hc
  have hi0 : i ≠ 0 := by
    intro hz
    rw [hz] at hi
    norm_num at hi
  constructor
  · linear_combination (h + hc) / 2
  · have hz : ((d : K) + e*u + f*u^2) * i = 0 := by
      linear_combination (h - hc) / 2
    exact (mul_eq_zero.mp hz).resolve_right hi0


/-- A cubic minimal polynomial rules out nonzero quadratic relations. -/
theorem rrTriple_independent_of_minpoly {K : Type*} [Field K] [CharZero K]
    (u : K) (hdeg : (minpoly ℚ u).natDegree = 3)
    (a b c : ℤ) (h : (a : K) + b*u + c*u^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let p : Polynomial ℚ := Polynomial.C (a : ℚ) +
    Polynomial.C (b : ℚ) * Polynomial.X +
    Polynomial.C (c : ℚ) * Polynomial.X^2
  have hp : Polynomial.aeval u p = 0 := by
    change (Polynomial.aeval u) (Polynomial.C (a : ℚ) +
      Polynomial.C (b : ℚ) * Polynomial.X +
      Polynomial.C (c : ℚ) * Polynomial.X^2) = 0
    rw [map_add, map_add, map_mul, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
    simpa only [map_intCast] using h
  have hd : minpoly ℚ u ∣ p := minpoly.dvd ℚ u hp
  have hbound : p.natDegree ≤ 2 := by
    dsimp [p]
    compute_degree
  have hp0 : p = 0 := by
    by_contra hn
    have hh := Polynomial.natDegree_le_of_dvd hd hn
    omega
  have ha := congrArg (fun q : Polynomial ℚ => q.coeff 0) hp0
  have hb := congrArg (fun q : Polynomial ℚ => q.coeff 1) hp0
  have hc := congrArg (fun q : Polynomial ℚ => q.coeff 2) hp0
  change (Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X +
      Polynomial.C (c : ℚ) * Polynomial.X^2).coeff 0 = _ at ha
  change (Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X +
      Polynomial.C (c : ℚ) * Polynomial.X^2).coeff 1 = _ at hb
  change (Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X +
      Polynomial.C (c : ℚ) * Polynomial.X^2).coeff 2 = _ at hc
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at ha hb hc
  norm_num at ha hb hc
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hc⟩


/-- An irreducible cubic with root u is its monic minimal polynomial. -/
theorem rrCubic_minpoly_degree {K : Type*} [Field K] [CharZero K]
    (u : K) (hu : u^3 = 2)
    (hirr : Irreducible (Polynomial.X^3 - 2 : Polynomial ℚ)) :
    (minpoly ℚ u).natDegree = 3 := by
  have he : Polynomial.aeval u (Polynomial.X^3 - 2 : Polynomial ℚ) = 0 := by
    simp [hu, map_ofNat]
  have hm : (Polynomial.X^3 - 2 : Polynomial ℚ).Monic := by
    monicity <;> norm_num
  rw [← minpoly.eq_of_irreducible_of_monic hirr he hm]
  compute_degree <;> norm_num

/-- Combine the two real triples after conjugation. -/
theorem rrSix_independent_of_cubic {K : Type*} [Field K] [CharZero K]
    (u i : K) (hi : i^2 = -1) (σ : K →+* K)
    (huσ : σ u = u) (hiσ : σ i = -i)
    (hdeg : (minpoly ℚ u).natDegree = 3)
    (a b c d e f : ℤ)
    (h : (a : K) + b*u + c*u^2 + d*i + e*u*i + f*u^2*i = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  obtain ⟨hr, hi'⟩ := rrSix_split_conjugate u i hi σ huσ hiσ a b c d e f h
  obtain ⟨ha,hb,hc⟩ := rrTriple_independent_of_minpoly u hdeg a b c hr
  obtain ⟨hd,he,hf⟩ := rrTriple_independent_of_minpoly u hdeg d e f hi'
  exact ⟨ha,hb,hc,hd,he,hf⟩


/-- The cubic has no rational root, by coprimality of numerator and denominator. -/
theorem rrCubic_no_rat_root (q : ℚ) : q^3 ≠ 2 := by
  intro h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have he : (q.num : ℚ)^3 = 2 * (q.den : ℚ)^3 := by
    rw [← hq] at h
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hd)] at h
    exact h
  have hz : q.num^3 = 2 * (q.den : ℤ)^3 := by exact_mod_cast he
  have hn : q.num % 2 = 0 := by
    have hh : q.num^3 % 2 = 0 := by rw [hz]; omega
    by_contra hne
    have hx : q.num = 2 * (q.num / 2) + 1 := by omega
    have hp : q.num^3 = 2 * (4*(q.num/2)^3 + 6*(q.num/2)^2 + 3*(q.num/2)) + 1 := by
      calc
        q.num^3 = (2 * (q.num / 2) + 1)^3 := congrArg (fun z : ℤ => z^3) hx
        _ = _ := by ring
    omega
  have hd' : (q.den : ℤ) % 2 = 0 := by
    have hn' : q.num = 2 * (q.num / 2) := by omega
    rw [hn'] at hz
    have hh : (q.den : ℤ)^3 % 2 = 0 := by
      have hx : (q.den : ℤ)^3 = 4 * (q.num / 2)^3 := by
        nlinarith [hz]
      rw [hx]
      omega
    by_contra hne
    let t : ℤ := (q.den : ℤ) / 2
    have hx : (q.den : ℤ) = 2*t+1 := by dsimp [t]; omega
    have hp : (q.den : ℤ)^3 = 2*(4*t^3+6*t^2+3*t)+1 := by
      calc
        (q.den : ℤ)^3 = (2*t+1)^3 := congrArg (fun z : ℤ => z^3) hx
        _ = _ := by ring
    omega
  have hnum : 2 ∣ q.num.natAbs := by
    exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_iff_emod_eq_zero.mpr hn : (2 : ℤ) ∣ q.num)
  have hden : 2 ∣ q.den := by
    exact_mod_cast (Int.dvd_iff_emod_eq_zero.mpr hd' : (2 : ℤ) ∣ (q.den : ℤ))
  have hg := Nat.dvd_gcd hnum hden
  rw [q.reduced.gcd_eq_one] at hg
  norm_num at hg


theorem rrCubic_irreducible : Irreducible (Polynomial.X^3 - 2 : Polynomial ℚ) := by
  have hC : (2 : Polynomial ℚ) = Polynomial.C 2 := by
    exact (map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2).symm
  rw [hC]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (Polynomial.X^3 - Polynomial.C 2 : Polynomial ℚ).natDegree = 3 := by
      compute_degree!
    rw [hd]
    decide
  · intro q hq
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq
    exact rrCubic_no_rat_root q hq

theorem rrTargetMap_injective_cubic {K : Type*} [Field K] [CharZero K]
    (u i : K) (hu : u^3 = 2) (hi : i^2 = -1) (σ : K →+* K)
    (huσ : σ u = u) (hiσ : σ i = -i) :
    Function.Injective (rrTargetMap u i hu hi) := by
  apply rrTargetMap_injective_of_coefficients
  exact rrSix_independent_of_cubic u i hi σ huσ hiσ
    (rrCubic_minpoly_degree u hu rrCubic_irreducible)


/-- The complex realization is faithful for any real cube root of two. -/
theorem rrComplexTarget_injective (r : ℝ) (hr : r^3 = 2) :
    Function.Injective
      (rrTargetMap (r : ℂ) Complex.I
        (by exact_mod_cast hr) Complex.I_sq) := by
  apply rrTargetMap_injective_cubic (σ := Complex.conjAe.toRingHom)
  · simp
  · simp


noncomputable def rrRealRoot : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

theorem rrRealRoot_cube : rrRealRoot ^ 3 = 2 := by
  unfold rrRealRoot
  calc
    ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) =
        ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
          exact (Real.rpow_natCast _ 3).symm
    _ = (2 : ℝ) ^ ((1 / 3 : ℝ) * 3) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = 2 := by norm_num

noncomputable def rrComplexEmbedding : RRIntegralRing →+* ℂ :=
  rrTargetMap (rrRealRoot : ℂ) Complex.I
    (by exact_mod_cast rrRealRoot_cube) Complex.I_sq

theorem rrComplexEmbedding_injective : Function.Injective rrComplexEmbedding :=
  rrComplexTarget_injective rrRealRoot rrRealRoot_cube

theorem rrComplexEmbedding_eq_zero (x : RRIntegralRing) :
    rrComplexEmbedding x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply rrComplexEmbedding_injective
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]


/-- Transfer a checked finite-field pivot certificate to the complex realization. -/
theorem rrComplexClearedPivot_det {n : ℕ}
    (A : Matrix (Fin n) (Fin n) RRIntegralRing)
    (T : Matrix (Fin n) (Fin n) ℂ) (d : ℂ)
    (hc : rrComplexEmbedding.mapMatrix A = d • T)
    (M B : Matrix (Fin n) (Fin n) RRField)
    (he : ∀ i j, rrQuotientEval (A i j) = M i j)
    (h : rrInverseCheck M B = true) : T.det ≠ 0 := by
  exact rrClearedPivot_det rrComplexEmbedding rrComplexEmbedding_injective A T d hc M B he h

theorem rrComplexPivotExtract_det {m k n : ℕ}
    (J : Matrix (Fin m) (Fin k) RRIntegralRing)
    (rows : Fin n → Fin m) (cols : Fin n → Fin k)
    (M B : Matrix (Fin n) (Fin n) RRField)
    (he : ∀ i j, rrQuotientEval (J (rows i) (cols j)) = M i j)
    (h : rrInverseCheck M B = true) :
    (rrComplexEmbedding.mapMatrix (rrPivotExtract J rows cols)).det ≠ 0 := by
  have hn := rrPivotExtract_det rrQuotientEval J rows cols M B he h
  rw [← rrComplexEmbedding.map_det]
  intro hz
  exact hn ((rrComplexEmbedding_eq_zero _).mp hz)

end Multicubes
