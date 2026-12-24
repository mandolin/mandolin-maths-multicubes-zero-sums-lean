import PinnedD3ShapeExtract
import Mathlib.Tactic.Ring

namespace RR1296D3Bridge
open Polynomial Multicubes
open scoped BigOperators Matrix

theorem coeffs_modByMonic_iff_dvd {K : Type*} [Field K] {p q : Polynomial K}
    (hq : q.Monic) {m : Nat} (hd : q.natDegree = m) :
    (∀ h < m, (p %ₘ q).coeff h = 0) ↔ q ∣ p := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq]
  constructor
  · intro h
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < m
    · exact h j hj
    · apply Polynomial.coeff_eq_zero_of_degree_lt
      have hu : (p %ₘ q).degree < q.degree := Polynomial.degree_modByMonic_lt p hq
      rw [Polynomial.degree_eq_natDegree hq.ne_zero, hd] at hu
      exact lt_of_lt_of_le hu (by exact_mod_cast Nat.le_of_not_gt hj)
  · intro hz h hh
    simp [hz]

/-- Actual selected monomial for column j, exactly as rrChartMatrix reads it. -/
def pickedMonomial (b : RRLabel) (j : Fin (rrColumnCount (rrN b))) : Nat × Nat :=
  (rrMonomials (rrN b)).getD j.val (0,0)

noncomputable def branchNegSection {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) : Polynomial K :=
  ∑ j : Fin (rrColumnCount (rrN b)),
    C (v j * (-1)^(pickedMonomial b j).1) * X^(pickedMonomial b j).2

/-- For the actual G5 block (zero-based g=4), raw matrix-vector rows are exactly
the coefficients of the branch-section with s replaced by -1. -/
theorem branchNeg_row_eq {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (r : Fin (rrRowCount (rrN b))) (h : Nat)
    (hr : (rrChartRows b).getD r.val (0,0) = (4,h)) :
    (rrChartMatrix u i x y b *ᵥ v) r = (branchNegSection b v).coeff h := by
  have he (a k : Nat) :
      rrChartEntry u i x y (rrN b) (4,h) (a,k) =
        if k = h then (-1 : K)^a else 0 := by
    simp [rrChartEntry, rrChartFixedEntry, rrFixedJet, rrSimpleJet]
  simp only [Matrix.mulVec, dotProduct, rrChartMatrix, hr, branchNegSection,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show pickedMonomial b j = ((pickedMonomial b j).1, (pickedMonomial b j).2) from rfl, he]
  let m := pickedMonomial b j
  change (if m.2=h then (-1 : K)^m.1 else 0) * v j =
      (v j * (-1 : K)^m.1) * (if h=m.2 then 1 else 0)
  by_cases e : m.2 = h
  · rw [if_pos e, if_pos e.symm, mul_one]
    exact mul_comm _ _
  · rw [if_neg e, if_neg (Ne.symm e), mul_zero, zero_mul]

/-- A supplied truncated local expansion whose difference is divisible by z^3
has exactly the vanishing certified by these actual chart rows for orders ≤3.
hread is a row-provenance condition (true for the selected G5 prefix). -/
theorem branchNeg_local_order {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (m : Nat) (hm : m ≤ 3)
    (loc : Polynomial K) (hloc : X^3 ∣ loc - branchNegSection b v)
    (r : Fin m → Fin (rrRowCount (rrN b)))
    (hread : ∀ h : Fin m, (rrChartRows b).getD (r h).val (0,0) = (4,h.val)) :
    (∀ h, (rrChartMatrix u i x y b *ᵥ v) (r h) = 0) ↔ X^m ∣ loc := by
  have he (h : Fin m) : loc.coeff h.val = (branchNegSection b v).coeff h.val := by
    have hd := (Polynomial.X_pow_dvd_iff.mp hloc) h.val (by have hlt := h.isLt; omega)
    have hz : loc.coeff h.val - (branchNegSection b v).coeff h.val = 0 := by
      simpa only [Polynomial.coeff_sub] using hd
    exact sub_eq_zero.mp hz
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro hh j hj
    let h : Fin m := ⟨j,hj⟩
    rw [show j = h.val from rfl, he h, ← branchNeg_row_eq u i x y b v (r h) h.val (hread h)]
    exact hh h
  · intro hh h
    rw [branchNeg_row_eq u i x y b v (r h) h.val (hread h), ← he h]
    exact hh h.val h.isLt


/-- A chart row really exists at every h in the selected G5 prefix, given
the pinned row-length theorem. No numeric search, and no replay. -/
theorem branchNeg_rows_exist (b : RRLabel)
    (hlen : (rrChartRows b).length = rrRowCount (rrN b)) (m : Nat)
    (hm : m ≤ rrSelectedRows b ⟨4,by decide⟩) :
    ∃ r : Fin m → Fin (rrRowCount (rrN b)),
      ∀ h : Fin m, (rrChartRows b).getD (r h).val (0,0) = (4,h.val) := by
  classical
  have hmem (h : Fin m) : (4,h.val) ∈ rrChartRows b := by
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨⟨4,by decide⟩,List.mem_finRange _,?_⟩
    apply List.mem_map.mpr
    exact ⟨h.val,List.mem_range.mpr (lt_of_lt_of_le h.isLt hm),rfl⟩
  have hv (h : Fin m) : ∃ r : Fin (rrRowCount (rrN b)),
      (rrChartRows b).getD r.val (0,0) = (4,h.val) := by
    rcases List.mem_iff_getElem.mp (hmem h) with ⟨n, hn, he⟩
    refine ⟨⟨n,by simpa only [hlen] using hn⟩,?_⟩
    change ((rrChartRows b)[n]?).getD (0,0) = (4,h.val)
    rw [List.getElem?_eq_getElem hn]
    exact he
  let r : Fin m → Fin (rrRowCount (rrN b)) := fun h => Classical.choose (hv h)
  exact ⟨r,fun h => Classical.choose_spec (hv h)⟩


theorem branchNeg_selected_eq (b : RRLabel) :
    rrSelectedRows b ⟨4,by decide⟩ = (b.2 0).val := by
  norm_num [rrSelectedRows, rrFixedSteps]

private theorem pow_sub_dvd_of_dvd_sub {R : Type*} [CommRing R] (d a b : R)
    (h : d ∣ a-b) (n : Nat) : d ∣ a^n-b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ee : a^(n+1)-b^(n+1) = a*(a^n-b^n)+(a-b)*b^n := by ring
    rw [ee]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left h _)

noncomputable def branchNegLocalSection {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (S : Polynomial K) : Polynomial K :=
  ∑ j : Fin (rrColumnCount (rrN b)),
    C (v j) * S^(pickedMonomial b j).1 * X^(pickedMonomial b j).2

/-- Only the local coordinate condition s+1 = O(z^3) is needed; the matching
of all corresponding monomials/linear combinations is proved here. -/
theorem branchNeg_truncation {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (S : Polynomial K)
    (hs : X^3 ∣ S-C (-1)) :
    X^3 ∣ branchNegLocalSection b v S - branchNegSection b v := by
  rw [branchNegLocalSection, branchNegSection, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨R,hR⟩ := pow_sub_dvd_of_dvd_sub (X^3) S (C (-1)) hs (pickedMonomial b j).1
  refine ⟨C (v j)*R*X^(pickedMonomial b j).2, ?_⟩
  calc
    _ = C (v j)*(S^(pickedMonomial b j).1-(C (-1))^(pickedMonomial b j).1)*X^(pickedMonomial b j).2 := by
      rw [Polynomial.C_mul, Polynomial.C_pow]
      ring
    _ = _ := by rw [hR]; ring

/-- One full real fixed block, at its actual selected order and row positions.
The sole remaining local input is the coordinate truncation of the curve. -/
theorem branchNeg_full_selected {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (S : Polynomial K)
    (hs : X^3 ∣ S-C (-1))
    (hlen : (rrChartRows b).length = rrRowCount (rrN b)) :
    ∃ r : Fin (b.2 0).val → Fin (rrRowCount (rrN b)),
      (∀ h, (rrChartRows b).getD (r h).val (0,0) = (4,h.val)) ∧
      ((∀ h, (rrChartMatrix u i x y b *ᵥ v) (r h) = 0) ↔
        X^(b.2 0).val ∣ branchNegLocalSection b v S) := by
  let m := (b.2 0).val
  have hm : m ≤ rrSelectedRows b ⟨4,by decide⟩ := by rw [branchNeg_selected_eq]
  have hm3 : m ≤ 3 := Nat.le_of_lt (b.2 0).isLt
  obtain ⟨r,hr⟩ := branchNeg_rows_exist b hlen m hm
  exact ⟨r,hr,branchNeg_local_order u i x y b v m hm3 _ (branchNeg_truncation b v S hs) r hr⟩


/-- Explicit names for the same quartic literals the pinned equation stores inline. -/
noncomputable def quarticD {K : Type*} [Field K] (u : K) (g : Nat) : Polynomial K :=
  let m : K := if g = 6 then 1 else -1
  X^4 + C (m^3*(u+u^2))*X^3 +
    C (m^2*(2+u+u^2/2))*X^2 + C (m*(1+u+u^2/2))*X + C (u^2/2)

noncomputable def quarticZ {K : Type*} [Field K] (u : K) (g : Nat) : Polynomial K :=
  let m : K := if g = 6 then 1 else -1
  C (-1-u/2-u^2/2) + C (m*(-2-3*u/2-u^2))*X +
    C (m^2*(-1-3*u/2-u^2))*X^2 + C (m^3*(-1-u^2/2))*X^3

/-- Actual G7/G8 value rows, h=0..3, with no chart/coefficient hypotheses
except the provenance of the existing row. -/
theorem quartic_value_entry {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (r : Fin (rrRowCount (rrN b))) (j : Fin (rrColumnCount (rrN b)))
    (g h : Nat) (hg : g = 6 ∨ g = 7) (hh : h < 4)
    (hr : (rrChartRows b).getD r.val (0,0) = (g,h)) :
    rrChartMatrix u i x y b r j =
      ((X^(pickedMonomial b j).1 * (quarticZ u g)^(pickedMonomial b j).2) %ₘ quarticD u g).coeff h := by
  rcases hg with rfl|rfl
  · rw [rrChartMatrix,hr]
    simp [rrChartEntry, rrChartFixedEntry, rrFixedJet, rrQuarticJet,
      quarticZ, quarticD, hh, pickedMonomial]
  · rw [rrChartMatrix,hr]
    simp [rrChartEntry, rrChartFixedEntry, rrFixedJet, rrQuarticJet,
      quarticZ, quarticD, hh, pickedMonomial]

/-- Actual G7/G8 tangent rows, stored just after the four value rows.
This is the explicit tangent polynomial expression, not a proved local-ring adapter. -/
theorem quartic_tangent_entry {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (r : Fin (rrRowCount (rrN b))) (j : Fin (rrColumnCount (rrN b)))
    (g h : Nat) (hg : g = 6 ∨ g = 7) (hh : h < 4)
    (hr : (rrChartRows b).getD r.val (0,0) = (g,h+4)) :
    rrChartMatrix u i x y b r j =
      let a := (pickedMonomial b j).1
      let c := (pickedMonomial b j).2
      (2*(a : K)) * ((X^(a-1)*(quarticZ u g)^(c+2)) %ₘ quarticD u g).coeff h +
        (c : K) * ((X^(a+5)*(quarticZ u g)^(c-1)) %ₘ quarticD u g).coeff h := by
  have h4 : ¬ h+4 < 4 := by omega
  rcases hg with rfl|rfl
  · rw [rrChartMatrix,hr]
    simp [rrChartEntry, rrChartFixedEntry, rrFixedJet, rrQuarticJet,
      quarticZ, quarticD, h4, pickedMonomial]
  · rw [rrChartMatrix,hr]
    simp [rrChartEntry, rrChartFixedEntry, rrFixedJet, rrQuarticJet,
      quarticZ, quarticD, h4, pickedMonomial]

end RR1296D3Bridge
#print axioms RR1296D3Bridge.coeffs_modByMonic_iff_dvd
#print axioms RR1296D3Bridge.branchNeg_row_eq
#print axioms RR1296D3Bridge.branchNeg_local_order
#print axioms RR1296D3Bridge.branchNeg_rows_exist
#print axioms RR1296D3Bridge.branchNeg_selected_eq
#print axioms RR1296D3Bridge.branchNeg_truncation
#print axioms RR1296D3Bridge.branchNeg_full_selected
#print axioms RR1296D3Bridge.quartic_value_entry
#print axioms RR1296D3Bridge.quartic_tangent_entry

