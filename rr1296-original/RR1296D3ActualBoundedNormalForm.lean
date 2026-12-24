import RR1296D3InfinityLeadingNonCancellation
namespace RR1296D3ActualBoundedNormalForm
open Multicubes Polynomial RR1296D3ActualMonomialBasis RR1296D3ActualAffineNormalForm
open scoped BigOperators
variable {K : Type*} [Field K]
def cappedNormalForms (n : Nat) :=
  {p : Fin 3 → Polynomial K // ∀ j : Fin 3, ∀ a : Nat, n<a+2*j.val → (p j).coeff a=0}
def chartIndex (n : Nat) (hn : 4≤n) (j : Fin 3) (a : Fin (n-2*j.val+1)) :
    admissibleMonomial n :=
  ⟨(a.val,j.val),j.isLt,by have hj := j.isLt; have ha := a.isLt; omega⟩
noncomputable def boundedPolys (n : Nat) (hn : 4≤n) (v : admissibleMonomial n → K)
    (j : Fin 3) : Polynomial K :=
  ∑ a : Fin (n-2*j.val+1), monomial a.val (v (chartIndex n hn j a))
theorem boundedPolys_coeff_in (n : Nat) (hn : 4≤n) (v : admissibleMonomial n → K)
    (j : Fin 3) (a : Fin (n-2*j.val+1)) :
    (boundedPolys n hn v j).coeff a.val=v (chartIndex n hn j a) := by
  classical
  unfold boundedPolys
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
  · simp
  · intro k _ hk
    have hne : a.val≠k.val := fun h => hk (Fin.ext h.symm)
    simp [coeff_monomial,Ne.symm hne]
  · simp
theorem boundedPolys_coeff_out (n : Nat) (hn : 4≤n) (v : admissibleMonomial n → K)
    (j : Fin 3) (a : Nat) (ha : n<a+2*j.val) :
    (boundedPolys n hn v j).coeff a=0 := by
  classical
  unfold boundedPolys
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  have hne : a≠k.val := by intro h; have H := k.isLt; have hj := j.isLt; omega
  simp [coeff_monomial,Ne.symm hne]
noncomputable def toCapped (n : Nat) (hn : 4≤n) (v : admissibleMonomial n → K) :
    cappedNormalForms (K:=K) n :=
  ⟨boundedPolys n hn v,boundedPolys_coeff_out n hn v⟩
def fromCapped (n : Nat) (p : cappedNormalForms (K:=K) n) :
    admissibleMonomial n → K :=
  fun a => (p.val ⟨a.val.2,a.property.1⟩).coeff a.val.1
theorem from_to (n : Nat) (hn : 4≤n) (v : admissibleMonomial n → K) :
    fromCapped n (toCapped n hn v)=v := by
  funext a
  obtain ⟨⟨k,j⟩,hj,hk⟩ := a
  let jj : Fin 3 := ⟨j,hj⟩
  let kk : Fin (n-2*jj.val+1) := ⟨k,by dsimp [jj]; omega⟩
  change (boundedPolys n hn v jj).coeff kk.val=v _
  rw [boundedPolys_coeff_in]
  rfl
theorem to_from (n : Nat) (hn : 4≤n) (p : cappedNormalForms (K:=K) n) :
    toCapped n hn (fromCapped n p)=p := by
  apply Subtype.ext
  funext j
  ext a
  by_cases h : a<n-2*j.val+1
  · let aa : Fin (n-2*j.val+1) := ⟨a,h⟩
    change (boundedPolys n hn (fromCapped n p) j).coeff aa.val=(p.val j).coeff aa.val
    rw [boundedPolys_coeff_in]
    rfl
  · have hj := j.isLt
    have ha : n<a+2*j.val := by omega
    change (boundedPolys n hn (fromCapped n p) j).coeff a=(p.val j).coeff a
    rw [boundedPolys_coeff_out n hn (fromCapped n p) j a ha,p.property j a ha]
noncomputable def actualCappedEquiv (b : RRLabel) :
    (Fin (rrColumnCount (rrN b)) → K) ≃ cappedNormalForms (K:=K) (rrN b) where
  toFun v := toCapped (rrN b) (actual_rrN_bound b) (fun a => v ((actualMonomialEquiv b).symm a))
  invFun p := fun j => fromCapped (rrN b) p ((actualMonomialEquiv b) j)
  left_inv v := by
    funext j
    dsimp only
    rw [from_to]
    simp
  right_inv p := by
    have H : (fun a => fromCapped (rrN b) p ((actualMonomialEquiv b) ((actualMonomialEquiv b).symm a)))=fromCapped (rrN b) p := by
      funext a; simp
    dsimp only
    rw [H,to_from]
#print axioms boundedPolys_coeff_in
#print axioms boundedPolys_coeff_out
#print axioms actualCappedEquiv
end RR1296D3ActualBoundedNormalForm