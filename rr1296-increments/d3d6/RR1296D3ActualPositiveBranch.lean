import RR1296D3ActualRamifiedSection
namespace RR1296D3ActualPositiveBranch
open Polynomial D3Isolated RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualRamifiedSection RR1296D3LocalCurve RR1296D3Bridge
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem positive_branch_row_coeff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (h : Nat) :
    (∑ j, rrChartEntry u i x y (rrN b) (8,h)
        ((rrMonomials (rrN b)).getD j.val (0,0))*v j)
      = PowerSeries.coeff h (formalChartSection b v (PowerSeries.C (1:K))) := by
  unfold formalChartSection
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rrChartEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet,pickedMonomial,
    Fin.val_mk,show (8:Nat)<9 by decide,dif_pos,show ¬(8:Nat)=2 by decide,
    show ¬(8:Nat)=3 by decide,or_self,if_false,show ¬(8:Nat)=6 by decide,
    show ¬(8:Nat)=7 by decide,show ¬(8:Nat)=0 by decide,show ¬(8:Nat)=1 by decide,
    show ¬(8:Nat)=4 by decide,show ¬(8:Nat)=5 by decide,if_true,map_one,one_pow,mul_one,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  split_ifs <;> first | omega | simp
theorem positive_branch_block_iff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (m : Nat) (hm : m ≤ 3) (S : PowerSeries K)
    (h0 : PowerSeries.constantCoeff S=1)
    (hc : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    (∀ h < m, ∑ j, rrChartEntry u i x y (rrN b) (8,h)
       ((rrMonomials (rrN b)).getD j.val (0,0))*v j=0) ↔
      (PowerSeries.X : PowerSeries K)^m ∣ actualAffineToRamified S hc (actualColumnPoleSpaceEquiv b v).val := by
  have hs : (PowerSeries.X : PowerSeries K)^3 ∣ S-PowerSeries.C (1:K) :=
    formal_s_sub_order_three S 1 h0 (by norm_num) (by norm_num) (by simpa only [map_ofNat] using hc)
  have H := formalChartSection_congr b v S (PowerSeries.C (1:K)) _ hs
  have Hd : (PowerSeries.X : PowerSeries K)^m ∣ formalChartSection b v S -
      formalChartSection b v (PowerSeries.C (1:K)) := dvd_trans (pow_dvd_pow _ hm) H
  rw [actual_column_ramified_eval]
  simp_rw [positive_branch_row_coeff u i x y b v]
  rw [←PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h
    simpa only [sub_add_cancel] using dvd_add Hd h
  · intro h
    simpa only [sub_sub_cancel] using dvd_sub h Hd
#print axioms positive_branch_row_coeff
#print axioms positive_branch_block_iff
end RR1296D3ActualPositiveBranch


