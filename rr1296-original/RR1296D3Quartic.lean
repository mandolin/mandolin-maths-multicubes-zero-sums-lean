import RR1296D3Bridge

namespace RR1296D3Quartic
open Multicubes RR1296D3Bridge Polynomial
open scoped BigOperators Matrix

private theorem quartic_tail_degree {K : Type*} [Field K] (u m : K) :
    (C (m^3*(u+u^2))*X^3 +
      C (m^2*(2+u+u^2/2))*X^2 + C (m*(1+u+u^2/2))*X + C (u^2/2) :
      Polynomial K).degree < 4 := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ 4).2
  intro k hk
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,
    Polynomial.coeff_C,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg (Ne.symm h0),
    if_neg (Ne.symm h1),if_neg (Ne.symm h2),if_neg (Ne.symm h3),mul_zero,add_zero]

private theorem quartic_normalization {K : Type*} [Field K] (u m : K) :
    (X^4 + (C (m^3*(u+u^2))*X^3 +
      C (m^2*(2+u+u^2/2))*X^2 + C (m*(1+u+u^2/2))*X + C (u^2/2)) :
      Polynomial K).Monic ∧
    (X^4 + (C (m^3*(u+u^2))*X^3 +
      C (m^2*(2+u+u^2/2))*X^2 + C (m*(1+u+u^2/2))*X + C (u^2/2)) :
      Polynomial K).natDegree=4 := by
  let p : Polynomial K := C (m^3*(u+u^2))*X^3 +
      C (m^2*(2+u+u^2/2))*X^2 + C (m*(1+u+u^2/2))*X + C (u^2/2)
  change (X^4+p).Monic ∧ (X^4+p).natDegree=4
  have hd : p.degree < ((4 : Nat) : WithBot Nat) := quartic_tail_degree u m
  have hm := Polynomial.monic_X_pow_add hd
  refine ⟨hm,?_⟩
  have he : (X^4+p).degree = ((4 : Nat) : WithBot Nat) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by simpa only [Polynomial.degree_X_pow] using hd),Polynomial.degree_X_pow]
  rw [Polynomial.degree_eq_natDegree hm.ne_zero] at he
  exact_mod_cast he

theorem actual_quartic_monic_degree {K : Type*} [Field K] (u : K) (g : Nat) :
    (quarticD u g).Monic ∧ (quarticD u g).natDegree=4 := by
  simpa only [quarticD,add_assoc] using quartic_normalization u (if g=6 then 1 else -1)

private theorem C_mul_remainder {K : Type*} [Field K] (D p : Polynomial K)
    (hm : D.Monic) (t : K) :
    (C t*p)%ₘD = C t*(p%ₘD) := by
  apply (Polynomial.div_modByMonic_unique (C t*(p /ₘ D)) (C t*(p %ₘ D)) hm ?_).2
  constructor
  · calc
      C t*(p %ₘ D) + D*(C t*(p /ₘ D)) =
        C t*((p %ₘ D)+D*(p /ₘ D)) := by ring
      _ = C t*p := by rw [Polynomial.modByMonic_add_div]
  · have hd : (p %ₘ D).degree < D.degree := Polynomial.degree_modByMonic_lt p hm
    calc
      (C t*(p %ₘ D)).degree ≤ (C t).degree+(p %ₘ D).degree := Polynomial.degree_mul_le _ _
      _ ≤ (p %ₘ D).degree := by
        rw [add_comm (C t).degree]
        simpa only [add_zero] using add_le_add_right (Polynomial.degree_C_le : (C t).degree ≤ 0) (p %ₘ D).degree
      _ < D.degree := hd

private theorem sum_remainder_coeff {K ι : Type*} [Field K] [DecidableEq ι]
    (D : Polynomial K) (hD : D.Monic) (v : ι → K) (p : ι → Polynomial K)
    (s : Finset ι) (h : Nat) :
    ((∑ j ∈ s, C (v j)*p j)%ₘD).coeff h = ∑ j ∈ s, (p j%ₘD).coeff h * v j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.add_modByMonic,
      Polynomial.coeff_add, C_mul_remainder _ _ hD, Polynomial.coeff_C_mul, ih]
    rw [mul_comm (v j)]

def qOrder (b : RRLabel) (g : Nat) : Nat := if g=6 then (b.2 2).val else (b.2 3).val

theorem qSelected (b : RRLabel) (g : Fin 9) (hg : g.val=6 ∨ g.val=7) :
    rrSelectedRows b g = 4*qOrder b g.val := by
  rcases hg with h|h
  · have e : g = ⟨6,by decide⟩ := Fin.ext h
    rw [e]
    norm_num [rrSelectedRows,rrFixedSteps,qOrder]
    rfl
  · have e : g = ⟨7,by decide⟩ := Fin.ext h
    rw [e]
    norm_num [rrSelectedRows,rrFixedSteps,qOrder]
    rfl

theorem qOrder_lt (b : RRLabel) (g : Nat) : qOrder b g < 3 := by
  unfold qOrder
  split <;> exact Fin.isLt _

theorem qRowsExist (b : RRLabel) (g : Fin 9) (hg : g.val=6 ∨ g.val=7)
    (hlen : (rrChartRows b).length=rrRowCount (rrN b)) :
    ∃ r : Fin (qOrder b g.val) → Fin 4 → Fin (rrRowCount (rrN b)),
      ∀ k h, (rrChartRows b).getD (r k h).val (0,0) = (g.val,4*k.val+h.val) := by
  classical
  have hm (k : Fin (qOrder b g.val)) (h : Fin 4) :
      (g.val,4*k.val+h.val) ∈ rrChartRows b := by
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨g,List.mem_finRange _,?_⟩
    apply List.mem_map.mpr
    refine ⟨4*k.val+h.val,List.mem_range.mpr ?_,rfl⟩
    rw [qSelected b g hg]
    have hk := k.isLt
    have hh := h.isLt
    omega
  have hh (k : Fin (qOrder b g.val)) (h : Fin 4) :
      ∃ r : Fin (rrRowCount (rrN b)),
        (rrChartRows b).getD r.val (0,0) = (g.val,4*k.val+h.val) := by
    rcases List.mem_iff_getElem.mp (hm k h) with ⟨j,hj,he⟩
    refine ⟨⟨j,by simpa only [hlen] using hj⟩,?_⟩
    change ((rrChartRows b)[j]?).getD (0,0) = (g.val,4*k.val+h.val)
    rw [List.getElem?_eq_getElem hj]
    exact he
  exact ⟨fun k h => Classical.choose (hh k h),fun k h => Classical.choose_spec (hh k h)⟩

noncomputable def qValueMon {K : Type*} [Field K] (u : K) (g : Nat) (m : Nat × Nat) : Polynomial K :=
  X^m.1*(quarticZ u g)^m.2

noncomputable def qTangentMon {K : Type*} [Field K] (u : K) (g : Nat) (m : Nat × Nat) : Polynomial K :=
  C (2*(m.1:K))*(X^(m.1-1)*(quarticZ u g)^(m.2+2)) +
    C (m.2:K)*(X^(m.1+5)*(quarticZ u g)^(m.2-1))

noncomputable def valueSection {K : Type*} [Field K] (u : K)
    (g : Nat) (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) : Polynomial K :=
  ∑ j, C (v j)*qValueMon u g (pickedMonomial b j)

noncomputable def tangentSection {K : Type*} [Field K] (u : K)
    (g : Nat) (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) : Polynomial K :=
  ∑ j, C (v j)*qTangentMon u g (pickedMonomial b j)

theorem qValueRow {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Nat) (hg : g=6 ∨ g=7) (h : Fin 4)
    (r : Fin (rrRowCount (rrN b)))
    (hr : (rrChartRows b).getD r.val (0,0) = (g,h.val)) :
    (rrChartMatrix u i x y b *ᵥ v) r = (valueSection u g b v%ₘquarticD u g).coeff h.val := by
  rw [valueSection,sum_remainder_coeff _ (actual_quartic_monic_degree u g).1]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j hj
  rw [quartic_value_entry u i x y b r j g h.val hg h.isLt hr]
  rfl

theorem qTangentRow {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Nat) (hg : g=6 ∨ g=7) (h : Fin 4)
    (r : Fin (rrRowCount (rrN b)))
    (hr : (rrChartRows b).getD r.val (0,0) = (g,h.val+4)) :
    (rrChartMatrix u i x y b *ᵥ v) r = (tangentSection u g b v%ₘquarticD u g).coeff h.val := by
  rw [tangentSection,sum_remainder_coeff _ (actual_quartic_monic_degree u g).1]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j hj
  rw [quartic_tangent_entry u i x y b r j g h.val hg h.isLt hr]
  simp only [qTangentMon,Polynomial.add_modByMonic,
    C_mul_remainder _ _ (actual_quartic_monic_degree u g).1,Polynomial.coeff_add,Polynomial.coeff_C_mul]

/-- A full actual G7 or G8 block, including the label-zero case. No geometric
splitting hypothesis is needed for the remainder statement. -/
theorem qSelectedRows_iff {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Fin 9) (hg : g.val=6 ∨ g.val=7)
    (hlen : (rrChartRows b).length=rrRowCount (rrN b)) :
    ∃ r : Fin (qOrder b g.val) → Fin 4 → Fin (rrRowCount (rrN b)),
      (∀ k h, (rrChartRows b).getD (r k h).val (0,0) = (g.val,4*k.val+h.val)) ∧
      ((∀ k h, (rrChartMatrix u i x y b *ᵥ v) (r k h) = 0) ↔
        (0<qOrder b g.val → quarticD u g.val ∣ valueSection u g.val b v) ∧
        (1<qOrder b g.val → quarticD u g.val ∣ tangentSection u g.val b v)) := by
  obtain ⟨r,hr⟩ := qRowsExist b g hg hlen
  refine ⟨r,hr,?_⟩
  obtain ⟨hm,hd⟩ := actual_quartic_monic_degree u g.val
  have hv (k : Fin (qOrder b g.val)) (hk : k.val=0) (h : Fin 4) :
      (rrChartMatrix u i x y b *ᵥ v) (r k h) =
        (valueSection u g.val b v%ₘquarticD u g.val).coeff h.val := by
    apply qValueRow u i x y b v g.val hg h
    simpa only [hk,mul_zero,zero_add] using hr k h
  have ht (k : Fin (qOrder b g.val)) (hk : k.val=1) (h : Fin 4) :
      (rrChartMatrix u i x y b *ᵥ v) (r k h) =
        (tangentSection u g.val b v%ₘquarticD u g.val).coeff h.val := by
    apply qTangentRow u i x y b v g.val hg h
    simpa only [hk,mul_one,add_comm] using hr k h
  constructor
  · intro hz
    constructor
    · intro h0
      apply (coeffs_modByMonic_iff_dvd hm hd).1
      intro j hj
      rw [← hv ⟨0,h0⟩ rfl ⟨j,hj⟩]
      exact hz ⟨0,h0⟩ ⟨j,hj⟩
    · intro h1
      apply (coeffs_modByMonic_iff_dvd hm hd).1
      intro j hj
      rw [← ht ⟨1,h1⟩ rfl ⟨j,hj⟩]
      exact hz ⟨1,h1⟩ ⟨j,hj⟩
  · rintro ⟨hv0,ht0⟩ k h
    have hk := k.isLt
    have hh := qOrder_lt b g.val
    have e : k.val=0 ∨ k.val=1 := by omega
    rcases e with e|e
    · rw [hv k e h]
      exact (coeffs_modByMonic_iff_dvd hm hd).2 (hv0 (by omega)) h.val h.isLt
    · rw [ht k e h]
      exact (coeffs_modByMonic_iff_dvd hm hd).2 (ht0 (by omega)) h.val h.isLt

end RR1296D3Quartic
#print axioms RR1296D3Quartic.actual_quartic_monic_degree
#print axioms RR1296D3Quartic.qSelected
#print axioms RR1296D3Quartic.qRowsExist
#print axioms RR1296D3Quartic.qValueRow
#print axioms RR1296D3Quartic.qTangentRow
#print axioms RR1296D3Quartic.qSelectedRows_iff

