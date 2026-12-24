import RR1296D3ActualFiberCardinality
import RR1296D3ActualStalkBlockConditions
namespace RR1296D3ActualSupportMass
open Polynomial Multicubes RR1296D3ActualWeierstrassGeometry RR1296D3ActualWeierstrassRoots
open RR1296D3ActiveCurvePoints RR1296D3ActiveSimpleRoots RR1296D3ActiveFiberRemainder RR1296D3Quartic RR1296D3Bridge
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def distinctRootCount (f : Polynomial K) : Nat := by classical exact f.roots.toFinset.card
theorem distinctRootCount_eq (f : Polynomial K) (h : f.roots.Nodup) : distinctRootCount f=f.natDegree := by
  classical
  rw [distinctRootCount,Multiset.toFinset_card_of_nodup h,←(IsAlgClosed.splits f).natDegree_eq_card_roots]
noncomputable def weierSupportCount (u i : K) (g : ℕ) : Nat := by
  classical
  exact ∑ w ∈ (weierD u i g).roots.toFinset, distinctRootCount (X^3-C (2*w^3))
theorem weierSupportCount_eq (u i : K) (g : ℕ) (hu : u^3=2) (hi : i^2= -1) :
    weierSupportCount u i g=6 := by
  classical
  have H (w : K) (hw : w ∈ (weierD u i g).roots.toFinset) : distinctRootCount (X^3-C (2*w^3)) = 3 := by
    have hW := weier_root_sixth u i w g hu hi (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hw))
    have hw0 : w≠0 := by intro h; rw [h] at hW; norm_num at hW
    rw [distinctRootCount_eq _ (cubic_roots_nodup (2*w^3) (mul_ne_zero (by norm_num) (pow_ne_zero _ hw0))),natDegree_X_pow_sub_C]
  unfold weierSupportCount
  rw [Finset.sum_congr rfl H,Finset.sum_const,smul_eq_mul]
  change distinctRootCount (weierD u i g)*3=6
  rw [distinctRootCount_eq _ (weier_roots_nodup u i g hu hi),(weier_degree_monic u i g).2]
theorem quarticSupportCount_eq (u : K) (g : ℕ) (hu : u^3=2) : distinctRootCount (quarticD u g)=4 := by
  rw [distinctRootCount_eq _ (RR1296D3Separable.quartic_roots_nodup u g hu),(actual_quartic_monic_degree u g).2]
theorem activeSupportCount_eq (x y : Fin 4 → K) (g : Fin 4) (hg : goodParams x y) :
    distinctRootCount (rrVariableDivisor y g)=rrVariableRows g := by
  rw [distinctRootCount_eq _ (active_roots_nodup x y g hg),original_active_divisor_degree]
noncomputable def actualSupportMass (u i : K) (y : Fin 4 → K) (b : RRLabel) : Nat :=
  3*(b.1 0).val + 3*(b.1 1).val + weierSupportCount u i 2*(b.1 2).val + weierSupportCount u i 3*(b.1 3).val +
  (b.2 0).val + 2*(b.2 1).val + distinctRootCount (quarticD u 6)*qOrder b 6 + distinctRootCount (quarticD u 7)*qOrder b 7 +
  rrL b + ∑ g : Fin 4, distinctRootCount (rrVariableDivisor y g)
theorem actualSupportMass_eq (u i : K) (x y : Fin 4 → K) (b : RRLabel) (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) :
    actualSupportMass u i y b=3*rrN b-9 := by
  unfold actualSupportMass
  rw [weierSupportCount_eq u i 2 hu hi,weierSupportCount_eq u i 3 hu hi,quarticSupportCount_eq u 6 hu,quarticSupportCount_eq u 7 hu]
  simp_rw [activeSupportCount_eq x y _ hg]
  rw [rrVariableRows_count]
  have h : rrWeight b+rrL b+18=3*rrN b-9 := by
    have hb : 9+rrWeight b≤3*rrH b := by unfold rrH; omega
    unfold rrL rrN
    unfold rrH at hb ⊢
    omega
  rw [←h]
  simp [rrWeight,Fin.sum_univ_succ,qOrder] <;> omega
theorem infinitySupportCount_eq : distinctRootCount (X^3-C (1/4:K))=3 := by
  rw [distinctRootCount_eq _ (cubic_roots_nodup (1/4:K) (by norm_num)),natDegree_X_pow_sub_C]
theorem actualWeightedDegreeNine (u i : K) (x y : Fin 4 → K) (b : RRLabel) (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) :
    (distinctRootCount (X^3-C (1/4:K)) : ℤ)*(rrN b : ℤ) - (actualSupportMass u i y b : ℤ)=9 := by
  rw [infinitySupportCount_eq,actualSupportMass_eq u i x y b hu hi hg]
  have hn : 3*rrN b≥9 := by unfold rrN; omega
  omega
#print axioms actualSupportMass_eq
#print axioms actualWeightedDegreeNine
end RR1296D3ActualSupportMass
