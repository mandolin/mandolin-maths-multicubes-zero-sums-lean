import RR1296D3Quartic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

namespace RR1296D3QuarticJets
open Multicubes RR1296D3Bridge RR1296D3Quartic Polynomial
open scoped BigOperators Matrix

theorem dvd_iff_eval_on_distinct_roots {K : Type*} [Field K] {D p : Polynomial K}
    (hs : D.Splits) (hn : D.roots.Nodup) (hD : D ≠ 0) :
    D ∣ p ↔ ∀ a ∈ D.roots, p.eval a=0 := by
  classical
  constructor
  · rintro ⟨r,rfl⟩ a ha
    have e : D.eval a=0 := Polynomial.isRoot_of_mem_roots ha
    rw [Polynomial.eval_mul,e,zero_mul]
  · intro h
    by_cases hp : p=0
    · simp [hp]
    · apply (hs.dvd_iff_roots_le_roots hD hp).2
      apply Multiset.le_iff_count.2
      intro a
      by_cases ha : a ∈ D.roots
      · have H : a ∈ p.roots := (Polynomial.mem_roots hp).2 (h a ha)
        exact (Multiset.nodup_iff_count_le_one.mp hn a).trans (Nat.succ_le_of_lt
          (Multiset.count_pos.mpr H))
      · rw [Multiset.count_eq_zero.mpr ha]
        exact Nat.zero_le _

noncomputable def localS {K : Type*} [Field K] (a : K) : PowerSeries K :=
  PowerSeries.C a+PowerSeries.X

theorem localS_coeff_zero {K : Type*} [Field K] (a : K) :
    PowerSeries.constantCoeff (localS a)=a := by simp [localS]

theorem localS_coeff_one {K : Type*} [Field K] (a : K) :
    PowerSeries.coeff 1 (localS a)=1 := by
  simp [localS,PowerSeries.coeff_C,PowerSeries.coeff_X]

/-- Differentiating the actual curve in the formal x=a+t chart at its origin
gives precisely the unit multiple used in the frozen tangent rows. -/
theorem formal_curve_first_tangent {K : Type*} [Field K] (a z0 : K) (Zf : PowerSeries K)
    (hz0 : PowerSeries.constantCoeff Zf=z0) (h6 : (6:K) ≠ 0)
    (hc : PowerSeries.C (4:K)*Zf^3 = (localS a)^6-1) :
    2*z0^2 * PowerSeries.coeff 1 Zf = a^5 := by
  have e := congrArg (PowerSeries.coeff (R:=K) 1) hc
  simp only [PowerSeries.coeff_one_mul,PowerSeries.coeff_one_pow,PowerSeries.coeff_C,
    PowerSeries.constantCoeff_C,map_sub,PowerSeries.coeff_one,localS_coeff_one,
    localS_coeff_zero,hz0] at e
  norm_num at e
  have hz : (6:K)*(2*z0^2*PowerSeries.coeff 1 Zf-a^5)=0 := by linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h6)

noncomputable def fullFormalSection {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (a : K) (Zf : PowerSeries K) : PowerSeries K :=
  ∑ j, PowerSeries.C (v j)*(localS a)^(pickedMonomial b j).1*Zf^(pickedMonomial b j).2

theorem actual_value_is_formal_coeff_zero {K : Type*} [Field K] (u a : K) (g : Nat)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (Zf : PowerSeries K)
    (hZ : PowerSeries.constantCoeff Zf=(quarticZ u g).eval a) :
    (valueSection u g b v).eval a=PowerSeries.coeff 0 (fullFormalSection b v a Zf) := by
  simp [valueSection,qValueMon,fullFormalSection,Polynomial.eval_finsetSum,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,localS_coeff_zero,hZ,mul_assoc]

private theorem actual_tangent_monomial {K : Type*} [Field K] (u a : K) (g : Nat)
    (m : Nat × Nat) (Zf : PowerSeries K)
    (hZ : PowerSeries.constantCoeff Zf=(quarticZ u g).eval a)
    (h6 : (6:K) ≠ 0)
    (hc : PowerSeries.C (4:K)*Zf^3 = (localS a)^6-1) :
    (qTangentMon u g m).eval a=
      2*((quarticZ u g).eval a)^2 * PowerSeries.coeff 1 ((localS a)^m.1 * Zf^m.2) := by
  let z := (quarticZ u g).eval a
  have ht := formal_curve_first_tangent a z Zf hZ h6 hc
  simp only [qTangentMon,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,PowerSeries.coeff_one_mul,
    PowerSeries.coeff_one_pow,map_pow,localS_coeff_zero,localS_coeff_one,hZ]
  change 2*(m.1:K)*(a^(m.1-1)*z^(m.2+2))+(m.2:K)*(a^(m.1+5)*z^(m.2-1)) =
    2*z^2*((m.1:K)*1*a^(m.1-1)*z^m.2+
        (m.2:K)*PowerSeries.coeff 1 Zf*z^(m.2-1)*a^m.1)
  rw [pow_add z m.2 2,pow_add a m.1 5]
  linear_combination -(m.2:K)*z^(m.2-1)*a^m.1*ht

theorem actual_tangent_is_formal_coeff_one {K : Type*} [Field K] (u a : K) (g : Nat)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (Zf : PowerSeries K)
    (hZ : PowerSeries.constantCoeff Zf=(quarticZ u g).eval a)
    (h6 : (6:K) ≠ 0)
    (hc : PowerSeries.C (4:K)*Zf^3 = (localS a)^6-1) :
    (tangentSection u g b v).eval a=
      2*((quarticZ u g).eval a)^2 * PowerSeries.coeff 1 (fullFormalSection b v a Zf) := by
  simp only [tangentSection,fullFormalSection,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [actual_tangent_monomial u a g (pickedMonomial b j) Zf hZ h6 hc]
  simp only [mul_assoc,PowerSeries.coeff_one_mul,PowerSeries.coeff_C,
    PowerSeries.constantCoeff_C,show (1:Nat)≠0 by decide,if_false,zero_mul,zero_add]
  ring

theorem actual_quartic_selected_formal_vanishing {K : Type*} [Field K]
    (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 9) (hg : g.val=6 ∨ g.val=7)
    (hlen : (rrChartRows b).length=rrRowCount (rrN b))
    (hs : (quarticD u g.val).Splits) (hn : (quarticD u g.val).roots.Nodup)
    (h6 : (6:K) ≠ 0) (h2 : (2:K) ≠ 0)
    (Zf : K → PowerSeries K)
    (hz : ∀ a ∈ (quarticD u g.val).roots, (quarticZ u g.val).eval a ≠ 0)
    (hZ : ∀ a ∈ (quarticD u g.val).roots,
      PowerSeries.constantCoeff (Zf a)=(quarticZ u g.val).eval a)
    (hc : ∀ a ∈ (quarticD u g.val).roots, PowerSeries.C (4:K)*(Zf a)^3 = (localS a)^6-1) :
    ∃ r : Fin (qOrder b g.val) → Fin 4 → Fin (rrRowCount (rrN b)),
      (∀ k h, (rrChartRows b).getD (r k h).val (0,0) = (g.val,4*k.val+h.val)) ∧
      ((∀ k h, (rrChartMatrix u i x y b *ᵥ v) (r k h)=0) ↔
       ∀ a ∈ (quarticD u g.val).roots,
        (PowerSeries.X : PowerSeries K)^(qOrder b g.val) ∣ fullFormalSection b v a (Zf a)) := by
  obtain ⟨r,hr,hmatrix⟩ := qSelectedRows_iff u i x y b v g hg hlen
  refine ⟨r,hr,hmatrix.trans ?_⟩
  let m := qOrder b g.val
  have hm := qOrder_lt b g.val
  have hD := (actual_quartic_monic_degree u g.val).1.ne_zero
  rw [dvd_iff_eval_on_distinct_roots hs hn hD,dvd_iff_eval_on_distinct_roots hs hn hD]
  simp only [PowerSeries.X_pow_dvd_iff]
  constructor
  · rintro ⟨h0,h1⟩ a ha j hj
    have e : j=0 ∨ j=1 := by omega
    rcases e with rfl|rfl
    · rw [← actual_value_is_formal_coeff_zero u a g.val b v (Zf a) (hZ a ha)]
      exact h0 hj a ha
    · have he := actual_tangent_is_formal_coeff_one u a g.val b v (Zf a) (hZ a ha) h6 (hc a ha)
      rw [h1 hj a ha] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero h2 (pow_ne_zero _ (hz a ha)))
  · intro h
    constructor
    · intro hm a ha
      rw [actual_value_is_formal_coeff_zero u a g.val b v (Zf a) (hZ a ha)]
      exact h a ha 0 hm
    · intro hm a ha
      rw [actual_tangent_is_formal_coeff_one u a g.val b v (Zf a) (hZ a ha) h6 (hc a ha),h a ha 1 hm,mul_zero]

end RR1296D3QuarticJets
#print axioms RR1296D3QuarticJets.dvd_iff_eval_on_distinct_roots
#print axioms RR1296D3QuarticJets.formal_curve_first_tangent
#print axioms RR1296D3QuarticJets.actual_value_is_formal_coeff_zero
#print axioms RR1296D3QuarticJets.actual_tangent_is_formal_coeff_one
#print axioms RR1296D3QuarticJets.actual_quartic_selected_formal_vanishing

