import RR1296D3InfinityLaurentExact
namespace RR1296D3InfinityPoleIff
open RR1296D3InfinityLaurent RR1296D3InfinityLaurentExact RR1296D3InfinityActualBranch
open RR1296D3InfinityLeadingNonCancellation RR1296D3InfinityFormalSection HahnSeries
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K]
def capped (n : Nat) (p : Fin 3 → Polynomial K) : Prop :=
  ∀ j : Fin 3, ∀ a : Nat, n<a+2*j.val → (p j).coeff a=0
theorem truncate_eq (n m : Nat) (hn : 4 ≤ n) (hnm : n ≤ m)
    (p : Fin 3 → Polynomial K) (hp : capped n p) (W : PowerSeries K) :
    rawAt m p W = rawAt n p W := by
  classical
  unfold rawAt
  apply Finset.sum_congr rfl
  intro j _
  let f : Nat → LaurentSeries K := fun a =>
    single (-(a:ℤ)-2*j.val) ((p j).coeff a) * (W : LaurentSeries K)^j.val
  change (∑ a : Fin (m-2*j.val+1), f a.val) = (∑ a : Fin (n-2*j.val+1), f a.val)
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset
  · apply Finset.range_subset_range.mpr
    omega
  · intro a ha hna
    simp only [Finset.mem_range] at ha hna
    have hj := j.isLt
    dsimp [f]
    rw [hp j a (by omega)]
    simp
variable [CharZero K] [IsAlgClosed K]
theorem pole_bound_iff (n m : Nat) (hn : 4 ≤ n) (hnm : n ≤ m)
    (p : Fin 3 → Polynomial K) (hp : capped m p) :
    capped n p ↔ ∀ a ∈ (infinityResiduePoly (K:=K)).roots, ∀ W : PowerSeries K,
      PowerSeries.constantCoeff W=a →
      PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6 →
      ∀ k : ℤ, k< -(n:ℤ) → (rawAt m p W).coeff k=0 := by
  classical
  constructor
  · intro h a ha W hw hW k hk
    rw [truncate_eq n m hn hnm p h W]
    exact no_lower_coeff n hn p W k hk
  · intro h
    by_contra hncap
    have ex : ∃ r : Nat, n ≤ r ∧ capped r p := ⟨m,hnm,hp⟩
    let r := Nat.find ex
    have hr := Nat.find_spec ex
    have hrm : r ≤ m := Nat.find_min' ex ⟨hnm,hp⟩
    have hnr : n<r := by
      have hh : n≠r := fun e => hncap (e ▸ hr.2)
      omega
    have htop : ∃ j : Fin 3, (p j).coeff (r-2*j.val)≠0 := by
      by_contra htop
      push_neg at htop
      have hc : capped (r-1) p := by
        intro j a ha
        by_cases ht : r<a+2*j.val
        · exact hr.2 j a ht
        · have hj := j.isLt
          have he : a=r-2*j.val := by omega
          rw [he,htop j]
      have H := Nat.find_min' ex (m:=r-1) ⟨by omega,hc⟩
      omega
    obtain ⟨a,ha,W,hWa,hW,hnz,_⟩ := exact_pole_in_some_actual_infinity r (by omega) p htop
    have H := h a ha W hWa hW (-(r:ℤ)) (by omega)
    rw [truncate_eq r m (by omega) hrm p hr.2 W] at H
    exact hnz H
#print axioms truncate_eq
#print axioms pole_bound_iff
end RR1296D3InfinityPoleIff

