import PinnedD3ShapeExtract
import RR1296D4B2MasterRawSimple
import Mathlib.Data.ZMod.Basic
namespace Multicubes
set_option maxHeartbeats 3000000
def rrTwoStep {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) : Fin 2 → K :=
  ![-q*v 1, v 0-p*v 1]

def rrTwoIter {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) :
    ℕ → Fin 2 → K
  | 0 => v
  | n+1 => rrTwoStep p q (rrTwoIter p q v n)

open Polynomial in
noncomputable def rrTwoPoly {K : Type*} [Field K] (v : Fin 2 → K) : Polynomial K :=
  C (v 0)+C (v 1)*X

open Polynomial in
theorem rrTwoStep_identity {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) :
    X * rrTwoPoly v - rrTwoPoly (rrTwoStep p q v) =
      (X^2+C p*X+C q)*C (v 1) := by
  simp [rrTwoPoly, rrTwoStep, sub_eq_add_neg, Polynomial.C_add,
    Polynomial.C_mul, Polynomial.C_neg]
  ring

open Polynomial in
theorem rrTwoIter_dvd {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) (n : ℕ) :
    (X^2+C p*X+C q : Polynomial K) ∣
      X^n * rrTwoPoly v - rrTwoPoly (rrTwoIter p q v n) := by
  induction n with
  | zero => simp [rrTwoIter]
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨X*z+C (rrTwoIter p q v n 1), ?_⟩
    have hs := rrTwoStep_identity p q (rrTwoIter p q v n)
    simp only [rrTwoIter, pow_succ]
    calc
      X^n*X*rrTwoPoly v - rrTwoPoly (rrTwoStep p q (rrTwoIter p q v n)) =
        X*(X^n*rrTwoPoly v-rrTwoPoly (rrTwoIter p q v n)) +
        (X*rrTwoPoly (rrTwoIter p q v n)-rrTwoPoly (rrTwoStep p q (rrTwoIter p q v n))) := by ring
      _ = _ := by rw [hz, hs]; ring

open Polynomial in
theorem rrTwoIter_mod {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) (n : ℕ) :
    (X^n * rrTwoPoly v) %ₘ (X^2+C p*X+C q) =
      rrTwoPoly (rrTwoIter p q v n) %ₘ (X^2+C p*X+C q) := by
  apply Polynomial.modByMonic_eq_of_dvd_sub
  · monicity <;> norm_num
  · exact rrTwoIter_dvd p q v n


open Polynomial in
theorem rrTwoPoly_degree {K : Type*} [Field K] (v : Fin 2 → K) :
    (rrTwoPoly v).degree ≤ 1 := by
  unfold rrTwoPoly
  apply le_trans (Polynomial.degree_add_le _ _) (max_le _ _)
  · exact le_trans Polynomial.degree_C_le (by decide)
  · simpa only [pow_one,Nat.cast_one] using (Polynomial.degree_C_mul_X_pow_le 1 (v 1))

open Polynomial in
theorem rrTwoIter_exact {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) (n : ℕ) :
    (X^n * rrTwoPoly v) %ₘ (X^2+C p*X+C q) =
      rrTwoPoly (rrTwoIter p q v n) := by
  rw [rrTwoIter_mod]
  have hm : (X^2+C p*X+C q : Polynomial K).Monic := by monicity <;> norm_num
  apply (Polynomial.modByMonic_eq_self_iff hm).2
  have hp : (C p*X : Polynomial K).degree ≤ 1 := by
    simpa only [pow_one,Nat.cast_one] using (Polynomial.degree_C_mul_X_pow_le 1 p)
  have hx : (X^2 : Polynomial K).degree = 2 := by simp
  have hd : (X^2+C p*X : Polynomial K).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hx
    · rw [hx]; exact lt_of_le_of_lt hp (by decide)
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · rw [hd]; exact lt_of_le_of_lt (rrTwoPoly_degree _) (by decide)
  · rw [hd]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

open Polynomial in
theorem rrTwoPoly_coeff {K : Type*} [Field K] (v : Fin 2 → K) (h : Fin 2) :
    (rrTwoPoly v).coeff h.val = v h := by
  fin_cases h <;> simp only [rrTwoPoly, Polynomial.coeff_add,
    Polynomial.C_mul_X_eq_monomial, Polynomial.coeff_monomial,
    Polynomial.coeff_C] <;> norm_num <;> congr 1 <;> apply Fin.ext <;> decide

open Polynomial in
theorem rrTwoPower_coeff {K : Type*} [Field K] (p q : K) (n : ℕ) (h : Fin 2) :
    ((X^n : Polynomial K) %ₘ (X^2+C p*X+C q)).coeff h.val =
      rrTwoIter p q ![1,0] n h := by
  have he : rrTwoPoly (![1,0] : Fin 2 → K) = 1 := by simp [rrTwoPoly]
  have ht := rrTwoIter_exact p q (![1,0] : Fin 2 → K) n
  rw [he, mul_one] at ht
  rw [ht, rrTwoPoly_coeff]

def rrWeierstrassComputable {K : Type*} [Field K] (u i : K)
    (g h a b : ℕ) : K :=
  let c := u^2*i/2
  let p := if g = 2 then 0 else c
  let q := if g = 2 then -(c^2) else c^2
  let e := (a+b)/3
  if h/2 = (a+b)%3 then
    2^e * rrTwoIter p q ![1,0] (3*e+b) ⟨h%2,Nat.mod_lt _ (by decide)⟩
  else 0

open Polynomial in
theorem rrWeierstrassComputable_eq {K : Type*} [Field K] (u i : K)
    (g h a b : ℕ) :
    rrWeierstrassJet u i g h a b = rrWeierstrassComputable u i g h a b := by
  unfold rrWeierstrassJet rrWeierstrassComputable
  split_ifs <;> try rfl
  · have he := rrTwoPower_coeff (0 : K) (-(u^2*i/2)^2)
      (3*((a+b)/3)+b) ⟨h%2,Nat.mod_lt _ (by decide)⟩
    simp only [map_zero, zero_mul, add_zero, map_neg] at he
    simpa only [sub_eq_add_neg] using
      (congrArg (fun z : K => 2^((a+b)/3)*z) he)
  · have he := rrTwoPower_coeff (u^2*i/2) ((u^2*i/2)^2)
      (3*((a+b)/3)+b) ⟨h%2,Nat.mod_lt _ (by decide)⟩
    exact congrArg (fun z : K => 2^((a+b)/3)*z) he


/-- Companion recurrence for a general monic quartic. -/
def rrFourStep {K : Type*} [Field K] (d : Fin 4 → K) (v : Fin 4 → K) : Fin 4 → K :=
  ![-d 0*v 3, v 0-d 1*v 3, v 1-d 2*v 3, v 2-d 3*v 3]

def rrFourIter {K : Type*} [Field K] (d : Fin 4 → K) (v : Fin 4 → K) :
    ℕ → Fin 4 → K
  | 0 => v
  | n+1 => rrFourStep d (rrFourIter d v n)

open Polynomial in
noncomputable def rrFourPoly {K : Type*} [Field K] (v : Fin 4 → K) : Polynomial K :=
  C (v 0)+C (v 1)*X+C (v 2)*X^2+C (v 3)*X^3

open Polynomial in
theorem rrFourStep_identity {K : Type*} [Field K] (d v : Fin 4 → K) :
    X * rrFourPoly v - rrFourPoly (rrFourStep d v) =
      (X^4+rrFourPoly d)*C (v 3) := by
  simp [rrFourPoly, rrFourStep, sub_eq_add_neg, Polynomial.C_add,
    Polynomial.C_mul, Polynomial.C_neg]
  ring

open Polynomial in
theorem rrFourIter_dvd {K : Type*} [Field K] (d v : Fin 4 → K) (n : ℕ) :
    (X^4+rrFourPoly d : Polynomial K) ∣
      X^n * rrFourPoly v - rrFourPoly (rrFourIter d v n) := by
  induction n with
  | zero => simp [rrFourIter]
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨X*z+C (rrFourIter d v n 3), ?_⟩
    have hs := rrFourStep_identity d (rrFourIter d v n)
    simp only [rrFourIter, pow_succ]
    calc
      X^n*X*rrFourPoly v - rrFourPoly (rrFourStep d (rrFourIter d v n)) =
        X*(X^n*rrFourPoly v-rrFourPoly (rrFourIter d v n)) +
        (X*rrFourPoly (rrFourIter d v n)-rrFourPoly (rrFourStep d (rrFourIter d v n))) := by ring
      _ = _ := by rw [hz, hs]; ring

open Polynomial in
theorem rrFourPoly_degree {K : Type*} [Field K] (v : Fin 4 → K) :
    (rrFourPoly v).degree ≤ 3 := by
  unfold rrFourPoly
  have h0 : (C (v 0)).degree ≤ (3 : WithBot ℕ) :=
    le_trans Polynomial.degree_C_le (by decide)
  have h1 : (C (v 1)*X).degree ≤ (3 : WithBot ℕ) := by
    simpa only [pow_one] using
      (le_trans (Polynomial.degree_C_mul_X_pow_le 1 (v 1)) (show (1 : WithBot ℕ) ≤ 3 by decide))
  have h2 : (C (v 2)*X^2).degree ≤ (3 : WithBot ℕ) :=
    le_trans (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
  have h3 : (C (v 3)*X^3).degree ≤ (3 : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow_le _ _
  repeat' apply le_trans (Polynomial.degree_add_le _ _) (max_le _ _)
  all_goals assumption


open Polynomial in
theorem rrFourDivisor_degree {K : Type*} [Field K] (d : Fin 4 → K) :
    (X^4+rrFourPoly d : Polynomial K).degree = 4 := by
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · simp
  · rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (rrFourPoly_degree _) (by decide)

open Polynomial in
theorem rrFourDivisor_monic {K : Type*} [Field K] (d : Fin 4 → K) :
    (X^4+rrFourPoly d : Polynomial K).Monic := by
  apply Polynomial.monic_X_pow_add
  exact lt_of_le_of_lt (rrFourPoly_degree _) (by decide)

open Polynomial in
theorem rrFourReduced {K : Type*} [Field K] (d v : Fin 4 → K) :
    rrFourPoly v %ₘ (X^4+rrFourPoly d) = rrFourPoly v := by
  apply (Polynomial.modByMonic_eq_self_iff (rrFourDivisor_monic d)).2
  rw [rrFourDivisor_degree]
  exact lt_of_le_of_lt (rrFourPoly_degree _) (by decide)

open Polynomial in
theorem rrFourIter_exact {K : Type*} [Field K] (d v : Fin 4 → K) (n : ℕ) :
    (X^n*rrFourPoly v) %ₘ (X^4+rrFourPoly d) =
      rrFourPoly (rrFourIter d v n) := by
  rw [Polynomial.modByMonic_eq_of_dvd_sub (rrFourDivisor_monic d) (rrFourIter_dvd d v n)]
  exact rrFourReduced d _

open Polynomial in
theorem rrFourPoly_coeff {K : Type*} [Field K] (v : Fin 4 → K) (h : Fin 4) :
    (rrFourPoly v).coeff h.val = v h := by
  fin_cases h <;> simp only [rrFourPoly, Polynomial.coeff_add,
    Polynomial.C_mul_X_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_monomial, Polynomial.coeff_C] <;> norm_num <;>
    congr 1 <;> apply Fin.ext <;> decide

def rrFourMul {K : Type*} [Field K] (d v w : Fin 4 → K) : Fin 4 → K :=
  fun h => ∑ j : Fin 4, w j * rrFourIter d v j.val h

open Polynomial in
theorem rrFourPoly_sum {K : Type*} [Field K] (v : Fin 4 → K) :
    rrFourPoly v = ∑ j : Fin 4, C (v j)*X^j.val := by
  simp [rrFourPoly, Fin.sum_univ_succ, add_assoc]

open Polynomial in
theorem rrFourPoly_linear {K : Type*} [Field K] (w : Fin 4 → K)
    (v : Fin 4 → Fin 4 → K) :
    rrFourPoly (fun h => ∑ j : Fin 4, w j * v j h) =
      ∑ j : Fin 4, C (w j)*rrFourPoly (v j) := by
  simp only [rrFourPoly_sum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro h hh
  ring

open Polynomial in
theorem rrFourMul_dvd {K : Type*} [Field K] (d v w : Fin 4 → K) :
    (X^4+rrFourPoly d : Polynomial K) ∣
      rrFourPoly v * rrFourPoly w - rrFourPoly (rrFourMul d v w) := by
  unfold rrFourMul
  rw [rrFourPoly_linear, rrFourPoly_sum w, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := rrFourIter_dvd d v j.val
  convert dvd_mul_of_dvd_right h (C (w j)) using 1 <;> ring

open Polynomial in
theorem rrFourMul_exact {K : Type*} [Field K] (d v w : Fin 4 → K) :
    (rrFourPoly v * rrFourPoly w) %ₘ (X^4+rrFourPoly d) =
      rrFourPoly (rrFourMul d v w) := by
  rw [Polynomial.modByMonic_eq_of_dvd_sub (rrFourDivisor_monic d) (rrFourMul_dvd d v w)]
  exact rrFourReduced d _


def rrFourPow {K : Type*} [Field K] (d v : Fin 4 → K) : ℕ → Fin 4 → K
  | 0 => ![1,0,0,0]
  | n+1 => rrFourMul d (rrFourPow d v n) v

open Polynomial in
theorem rrFourPoly_one {K : Type*} [Field K] :
    rrFourPoly (![1,0,0,0] : Fin 4 → K) = 1 := by simp [rrFourPoly]

open Polynomial in
theorem rrFourPow_exact {K : Type*} [Field K] (d v : Fin 4 → K) (n : ℕ) :
    (rrFourPoly v)^n %ₘ (X^4+rrFourPoly d) = rrFourPoly (rrFourPow d v n) := by
  induction n with
  | zero =>
    rw [pow_zero, rrFourPow, ← rrFourPoly_one (K := K)]
    exact rrFourReduced d _
  | succ n ih =>
    rw [pow_succ, Polynomial.mul_modByMonic, ih, rrFourReduced, rrFourMul_exact, rrFourPow]

def rrFourJetD {K : Type*} [Field K] (u m : K) : Fin 4 → K :=
  ![u^2/2, m*(1+u+u^2/2), m^2*(2+u+u^2/2), m^3*(u+u^2)]

def rrFourJetZ {K : Type*} [Field K] (u m : K) : Fin 4 → K :=
  ![-1-u/2-u^2/2, m*(-2-3*u/2-u^2), m^2*(-1-3*u/2-u^2), m^3*(-1-u^2/2)]

def rrFourMonomialCoeff {K : Type*} [Field K] (d z : Fin 4 → K)
    (a b : ℕ) (h : Fin 4) : K :=
  rrFourIter d (rrFourPow d z b) a h

open Polynomial in
theorem rrFourMonomialCoeff_exact {K : Type*} [Field K] (d z : Fin 4 → K)
    (a b : ℕ) (h : Fin 4) :
    ((X^a*(rrFourPoly z)^b) %ₘ (X^4+rrFourPoly d)).coeff h.val =
      rrFourMonomialCoeff d z a b h := by
  rw [Polynomial.mul_modByMonic, rrFourPow_exact]
  rw [← rrFourReduced d (rrFourPow d z b), ← Polynomial.mul_modByMonic,
    rrFourIter_exact, rrFourPoly_coeff]
  rfl

def rrQuarticComputable {K : Type*} [Field K] (u : K) (g h a b : ℕ) : K :=
  let m : K := if g = 6 then 1 else -1
  let d := rrFourJetD u m
  let z := rrFourJetZ u m
  if hh : h < 4 then rrFourMonomialCoeff d z a b ⟨h,hh⟩
  else if hh : h-4 < 4 then
    (2*(a : K))*rrFourMonomialCoeff d z (a-1) (b+2) ⟨h-4,hh⟩ +
    (b : K)*rrFourMonomialCoeff d z (a+5) (b-1) ⟨h-4,hh⟩
  else 0


open Polynomial in
theorem rrQuarticComputable_eq {K : Type*} [Field K] (u : K)
    (g h a b : ℕ) (hh : h < 8) :
    rrQuarticJet u g h a b = rrQuarticComputable u g h a b := by
  let m : K := if g = 6 then 1 else -1
  let d := rrFourJetD u m
  let z := rrFourJetZ u m
  have hd : (X^4+rrFourPoly d : Polynomial K) =
      X^4 + C (m^3*(u+u^2))*X^3 +
      C (m^2*(2+u+u^2/2))*X^2 + C (m*(1+u+u^2/2))*X + C (u^2/2) := by
    simp [d, rrFourJetD, rrFourPoly]
    ring
  have hz : rrFourPoly z =
      C (-1-u/2-u^2/2) + C (m*(-2-3*u/2-u^2))*X +
      C (m^2*(-1-3*u/2-u^2))*X^2 + C (m^3*(-1-u^2/2))*X^3 := by
    simp [z, rrFourJetZ, rrFourPoly]
  by_cases h4 : h < 4
  · have he := rrFourMonomialCoeff_exact d z a b ⟨h,h4⟩
    rw [hd,hz] at he
    simpa only [rrQuarticJet, rrQuarticComputable, if_pos h4, dif_pos h4, m, d, z] using he
  · have hr : h-4 < 4 := by omega
    have he := rrFourMonomialCoeff_exact d z (a-1) (b+2) ⟨h-4,hr⟩
    have hf := rrFourMonomialCoeff_exact d z (a+5) (b-1) ⟨h-4,hr⟩
    rw [hd,hz] at he hf
    simpa only [rrQuarticJet, rrQuarticComputable, if_neg h4, dif_neg h4, dif_pos hr, m, d, z] using
      (congrArg₂ (fun s t : K => (2*(a : K))*s + (b : K)*t) he hf)

def rrFixedComputable {K : Type*} [Field K] (u i : K) (g h a b : ℕ) : K :=
  if g = 2 ∨ g = 3 then rrWeierstrassComputable u i g h a b
  else if g = 6 ∨ g = 7 then rrQuarticComputable u g h a b
  else rrSimpleJet u g h a b

theorem rrFixedComputable_eq {K : Type*} [Field K] (u i : K)
    (g h a b : ℕ) (hh : h < 8) :
    rrFixedJet u i g h a b = rrFixedComputable u i g h a b := by
  unfold rrFixedJet rrFixedComputable
  split_ifs
  · exact rrWeierstrassComputable_eq u i g h a b
  · exact rrQuarticComputable_eq u g h a b hh
  · rfl


#print axioms rrFixedComputable_eq
end Multicubes


