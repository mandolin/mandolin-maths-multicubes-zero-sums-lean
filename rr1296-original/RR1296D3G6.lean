import RR1296D3LocalCurve

namespace RR1296D3G6
open Multicubes RR1296D3Bridge RR1296D3LocalCurve Polynomial
open scoped BigOperators Matrix

/-- The two actual coordinates of s^n in the algebra s²+s+1=0. -/
def residueCoeff {K : Type*} [Field K] (n k : Nat) : K :=
  if n%3 = k then 1 else if n%3 = 2 then -1 else 0

theorem eval_residue_pair {K : Type*} [Field K] (a : K) (hq : a^2+a+1=0) (n : Nat) :
    residueCoeff n 0 + a * residueCoeff n 1 = a^n := by
  have he : a^3-1=(a-1)*(a^2+a+1) := by ring
  rw [hq,mul_zero] at he
  have h3 : a^3=1 := sub_eq_zero.mp he
  have hp : a^n = a^(n%3) := by
    calc
      a^n = a^(3*(n/3)+n%3) := congrArg (fun e : Nat => a^e) (by omega)
      _ = a^(n%3) := by rw [pow_add,pow_mul,h3,one_pow,one_mul]
  have hm : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rw [hp]
  rcases hm with h|h|h
  · simp [residueCoeff,h]
  · simp [residueCoeff,h]
  · norm_num [residueCoeff,h]
    linear_combination -hq

theorem g6_selected_eq (b : RRLabel) :
    rrSelectedRows b ⟨5,by decide⟩ = 2*(b.2 1).val := by
  norm_num [rrSelectedRows, rrFixedSteps]

theorem g6_rows_exist (b : RRLabel)
    (hlen : (rrChartRows b).length = rrRowCount (rrN b)) :
    ∃ r : (h : Fin (b.2 1).val) → Fin 2 → Fin (rrRowCount (rrN b)),
      ∀ h k, (rrChartRows b).getD (r h k).val (0,0) = (5,2*h.val+k.val) := by
  classical
  have hmem (h : Fin (b.2 1).val) (k : Fin 2) :
      (5,2*h.val+k.val) ∈ rrChartRows b := by
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨⟨5,by decide⟩,List.mem_finRange _,?_⟩
    apply List.mem_map.mpr
    refine ⟨2*h.val+k.val,List.mem_range.mpr ?_,rfl⟩
    rw [g6_selected_eq]
    have hi := h.isLt
    have hk := k.isLt
    omega
  have hv (h : Fin (b.2 1).val) (k : Fin 2) :
      ∃ r : Fin (rrRowCount (rrN b)),
        (rrChartRows b).getD r.val (0,0) = (5,2*h.val+k.val) := by
    rcases List.mem_iff_getElem.mp (hmem h k) with ⟨n,hn,he⟩
    refine ⟨⟨n,by simpa only [hlen] using hn⟩,?_⟩
    change ((rrChartRows b)[n]?).getD (0,0) = (5,2*h.val+k.val)
    rw [List.getElem?_eq_getElem hn]
    exact he
  exact ⟨fun h k => Classical.choose (hv h k),fun h k => Classical.choose_spec (hv h k)⟩

theorem g6_entry {K : Type*} [Field K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (r : Fin (rrRowCount (rrN b))) (j : Fin (rrColumnCount (rrN b)))
    (h : Nat) (k : Fin 2)
    (hr : (rrChartRows b).getD r.val (0,0) = (5,2*h+k.val)) :
    rrChartMatrix u i x y b r j =
      if (pickedMonomial b j).2 = h then residueCoeff (pickedMonomial b j).1 k.val else 0 := by
  have hk := k.isLt
  have hd : (2*h+k.val)/2 = h := by omega
  have hm : (2*h+k.val)%2 = k.val := by omega
  rw [rrChartMatrix,hr]
  simp [rrChartEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet,hd,hm,pickedMonomial,residueCoeff]

noncomputable def atRootSection {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (a : K) : Polynomial K :=
  ∑ j : Fin (rrColumnCount (rrN b)),
    C (v j * a^(pickedMonomial b j).1) * X^(pickedMonomial b j).2

theorem formal_at_root {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (a : K) :
    formalChartSection b v (PowerSeries.C a) = (atRootSection b v a : PowerSeries K) := by
  change formalChartSection b v (PowerSeries.C a) =
    Polynomial.coeToPowerSeries.ringHom (atRootSection b v a)
  simp [formalChartSection,atRootSection,map_sum,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C,Polynomial.coe_X,mul_assoc]

/-- A real pinned G6 row pair evaluated at one of the two quadratic roots. -/
theorem g6_row_pair {K : Type*} [Field K] (u i a : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (h : Nat)
    (r : Fin 2 → Fin (rrRowCount (rrN b)))
    (hr : ∀ k : Fin 2, (rrChartRows b).getD (r k).val (0,0) = (5,2*h+k.val))
    (hq : a^2+a+1=0) :
    (rrChartMatrix u i x y b *ᵥ v) (r 0) + a*(rrChartMatrix u i x y b *ᵥ v) (r 1) =
      (atRootSection b v a).coeff h := by
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,
    atRootSection,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [g6_entry u i x y b (r 0) j h 0 (hr 0),g6_entry u i x y b (r 1) j h 1 (hr 1)]
  let m := pickedMonomial b j
  change (if m.2=h then residueCoeff m.1 0 else 0) * v j +
    a * ((if m.2=h then residueCoeff m.1 1 else 0) * v j) =
      (v j * a^m.1) * (if h=m.2 then 1 else 0)
  by_cases eh : m.2=h
  · simp only [if_pos eh,if_pos eh.symm,mul_one]
    calc
      _ = (residueCoeff m.1 0 + a*residueCoeff m.1 1)*v j := by ring
      _ = _ := by rw [eval_residue_pair a hq]; ring
  · simp only [if_neg eh,if_neg (Ne.symm eh),zero_mul,mul_zero,add_zero]

theorem local_at_root_iff {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (a : K) (S : PowerSeries K)
    (h0 : PowerSeries.constantCoeff S = a) (hq : a^2+a+1=0) (h6 : (6:K)≠0)
    (hc : S^6-1=4*(PowerSeries.X : PowerSeries K)^3) (m : Nat) (hm3 : m≤3) :
    ((PowerSeries.X : PowerSeries K)^m ∣ formalChartSection b v S) ↔
    ∀ h < m, (atRootSection b v a).coeff h=0 := by
  have h3 := formal_g6_residue_order_three S a h0 hq h6 hc
  have hd := formalChartSection_congr b v S _ _ h3
  rw [formal_at_root] at hd
  have hm : (PowerSeries.X : PowerSeries K)^m ∣
      formalChartSection b v S - (atRootSection b v a : PowerSeries K) :=
    dvd_trans (pow_dvd_pow _ hm3) hd
  have hiff : ((PowerSeries.X : PowerSeries K)^m ∣ (atRootSection b v a : PowerSeries K)) ↔
      ∀ h < m, (atRootSection b v a).coeff h=0 := by
    simp only [PowerSeries.X_pow_dvd_iff,Polynomial.coeff_coe]
  refine (show ((PowerSeries.X : PowerSeries K)^m ∣ formalChartSection b v S) ↔
      (PowerSeries.X : PowerSeries K)^m ∣ (atRootSection b v a : PowerSeries K) from
      ⟨fun h => by simpa only [sub_sub_cancel] using dvd_sub h hm,
       fun h => by simpa only [sub_add_cancel] using dvd_add hm h⟩).trans hiff

/-- Both actual G6 rows per jet degree vanish iff the complete formal section
vanishes at both distinct quadratic roots to the selected order. -/
theorem g6_full_formal_rows {K : Type*} [Field K]
    (u i a a' : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (S S' : PowerSeries K)
    (h0 : PowerSeries.constantCoeff S=a) (h0' : PowerSeries.constantCoeff S'=a')
    (hq : a^2+a+1=0) (hq' : a'^2+a'+1=0) (hne : a≠a') (h6 : (6:K)≠0)
    (hc : S^6-1=4*(PowerSeries.X : PowerSeries K)^3)
    (hc' : S'^6-1=4*(PowerSeries.X : PowerSeries K)^3)
    (hlen : (rrChartRows b).length=rrRowCount (rrN b)) :
    ∃ r : (h : Fin (b.2 1).val) → Fin 2 → Fin (rrRowCount (rrN b)),
      (∀ h k, (rrChartRows b).getD (r h k).val (0,0) = (5,2*h.val+k.val)) ∧
      ((∀ h k, (rrChartMatrix u i x y b *ᵥ v) (r h k)=0) ↔
       (PowerSeries.X : PowerSeries K)^(b.2 1).val ∣ formalChartSection b v S ∧
       (PowerSeries.X : PowerSeries K)^(b.2 1).val ∣ formalChartSection b v S') := by
  obtain ⟨r,hr⟩ := g6_rows_exist b hlen
  refine ⟨r,hr,?_⟩
  let m := (b.2 1).val
  have hm : m≤3 := Nat.le_of_lt (b.2 1).isLt
  rw [local_at_root_iff b v a S h0 hq h6 hc m hm,local_at_root_iff b v a' S' h0' hq' h6 hc' m hm]
  constructor
  · intro hv
    constructor
    · intro h hh
      let j : Fin m := ⟨h,hh⟩
      rw [show h = j.val from rfl,← g6_row_pair u i a x y b v j.val (r j) (hr j) hq]
      simp [hv]
    · intro h hh
      let j : Fin m := ⟨h,hh⟩
      rw [show h = j.val from rfl,← g6_row_pair u i a' x y b v j.val (r j) (hr j) hq']
      simp [hv]
  · rintro ⟨ha,ha'⟩ h k
    let A := rrChartMatrix u i x y b *ᵥ v
    have e : A (r h 0)+a*A (r h 1)=0 :=
      (g6_row_pair u i a x y b v h.val (r h) (hr h) hq).trans (ha h.val h.isLt)
    have e' : A (r h 0)+a'*A (r h 1)=0 :=
      (g6_row_pair u i a' x y b v h.val (r h) (hr h) hq').trans (ha' h.val h.isLt)
    have e1 : (a-a')*A (r h 1)=0 := by linear_combination e-e'
    have h1 : A (r h 1)=0 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hne)
    have h0r : A (r h 0)=0 := by simpa [h1] using e
    fin_cases k
    · exact h0r
    · exact h1


/-- Actual G6 entries transport to any extension field, since their values
are 0, 1, or -1 and their indices depend only on the label. -/
theorem g6_entry_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (r : Fin (rrRowCount (rrN b))) (j : Fin (rrColumnCount (rrN b)))
    (h : Nat) (k : Fin 2)
    (hr : (rrChartRows b).getD r.val (0,0) = (5,2*h+k.val)) :
    f (rrChartMatrix u i x y b r j) =
      rrChartMatrix (f u) (f i) (f ∘ x) (f ∘ y) b r j := by
  rw [g6_entry u i x y b r j h k hr,g6_entry (f u) (f i) (f ∘ x) (f ∘ y) b r j h k hr]
  unfold residueCoeff
  split_ifs <;> simp

theorem g6_row_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (u i : K) (x y : Fin 4 → K) (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (r : Fin (rrRowCount (rrN b))) (h : Nat) (k : Fin 2)
    (hr : (rrChartRows b).getD r.val (0,0) = (5,2*h+k.val)) :
    f ((rrChartMatrix u i x y b *ᵥ v) r) =
      (rrChartMatrix (f u) (f i) (f ∘ x) (f ∘ y) b *ᵥ (f ∘ v)) r := by
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [g6_entry_map f u i x y b r j h k hr]

/-- The base-field pinned G6 block may be tested in a splitting field.
The base field itself is not required to contain either quadratic root. -/
theorem g6_split_extension_formal_rows {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (u i : K) (a a' : L) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (S S' : PowerSeries L)
    (h0 : PowerSeries.constantCoeff S=a) (h0' : PowerSeries.constantCoeff S'=a')
    (hq : a^2+a+1=0) (hq' : a'^2+a'+1=0) (hne : a≠a') (h6 : (6:L)≠0)
    (hc : S^6-1=4*(PowerSeries.X : PowerSeries L)^3)
    (hc' : S'^6-1=4*(PowerSeries.X : PowerSeries L)^3)
    (hlen : (rrChartRows b).length=rrRowCount (rrN b)) :
    ∃ r : (h : Fin (b.2 1).val) → Fin 2 → Fin (rrRowCount (rrN b)),
      (∀ h k, (rrChartRows b).getD (r h k).val (0,0) = (5,2*h.val+k.val)) ∧
      ((∀ h k, (rrChartMatrix u i x y b *ᵥ v) (r h k)=0) ↔
       (PowerSeries.X : PowerSeries L)^(b.2 1).val ∣ formalChartSection b (f ∘ v) S ∧
       (PowerSeries.X : PowerSeries L)^(b.2 1).val ∣ formalChartSection b (f ∘ v) S') := by
  obtain ⟨r,hr,hs⟩ := g6_full_formal_rows (f u) (f i) a a' (f ∘ x) (f ∘ y) b (f ∘ v)
    S S' h0 h0' hq hq' hne h6 hc hc' hlen
  refine ⟨r,hr,?_⟩
  refine Iff.trans ?_ hs
  constructor
  · intro hh h k
    rw [← g6_row_map f u i x y b v (r h k) h.val k (hr h k), hh h k,map_zero]
  · intro hh h k
    apply f.injective
    rw [g6_row_map f u i x y b v (r h k) h.val k (hr h k), hh h k,map_zero]

end RR1296D3G6

#print axioms RR1296D3G6.eval_residue_pair
#print axioms RR1296D3G6.g6_rows_exist
#print axioms RR1296D3G6.g6_entry
#print axioms RR1296D3G6.g6_row_pair
#print axioms RR1296D3G6.local_at_root_iff
#print axioms RR1296D3G6.g6_full_formal_rows
#print axioms RR1296D3G6.g6_split_extension_formal_rows

