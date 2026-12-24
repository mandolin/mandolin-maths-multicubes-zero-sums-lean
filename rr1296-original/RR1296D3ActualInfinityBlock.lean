import RR1296D3ActualOriginInfinityBlocks
namespace RR1296D3ActualInfinityBlock
open Polynomial Multicubes RR1296D3ActualFixedActiveSections RR1296D3ActualOrigin
open RR1296D3ActualOriginInfinityBlocks RR1296D3ActualMonomialBasis RR1296D3Bridge
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem infinity_const_close (u : K) (hu : u^3=2) (W : PowerSeries K)
    (hW : PowerSeries.constantCoeff W=u/2)
    (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    (PowerSeries.X : PowerSeries K)^3 ∣ W-PowerSeries.C (u/2) := by
  have hu0 : u≠0 := by intro H; rw [H] at hu; norm_num at hu
  have c3 : (u/2)^3=(1/4:K) := by rw [div_pow,hu]; norm_num
  apply cube_close W (u/2) (div_ne_zero hu0 (by norm_num)) hW
  have Hc : W^3-(PowerSeries.C (u/2))^3=
      -PowerSeries.C (1/4:K)*PowerSeries.X^6 := by
    have H4 : PowerSeries.C (1/4:K)*PowerSeries.C (4:K)=1 := by rw [←map_mul]; norm_num
    rw [←map_pow,c3]
    calc
      _ = (PowerSeries.C (1/4:K)*PowerSeries.C (4:K))*W^3-PowerSeries.C (1/4:K) := by rw [H4,one_mul]
      _ = _ := by rw [mul_assoc,hc]; ring
  rw [Hc]
  refine ⟨-PowerSeries.C (1/4:K)*PowerSeries.X^3,?_⟩
  ring
theorem infinity_formal_close (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (u : K) (W : PowerSeries K) (h : (PowerSeries.X : PowerSeries K)^3 ∣ W-PowerSeries.C (u/2)) :
    (PowerSeries.X : PowerSeries K)^3 ∣ infinityColumn b v W-
       infinityColumn b v (PowerSeries.C (u/2)) := by
  unfold infinityColumn
  rw [←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (power_diff_dvd _ _ _ h _) _
theorem infinity_row_coeff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (h : Nat) :
    (∑ j, rrChartEntry u i x y (rrN b) (1,h)
        ((rrMonomials (rrN b)).getD j.val (0,0))*v j)
      = PowerSeries.coeff h (infinityColumn b v (PowerSeries.C (u/2))) := by
  unfold infinityColumn
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←map_pow,mul_comm (PowerSeries.C (v j)*PowerSeries.X^_) _,←mul_assoc,←map_mul]
  have H : 23-((pickedMonomial b j).1+23-rrN b)-2*(pickedMonomial b j).2 =
      rrN b-(pickedMonomial b j).1-2*(pickedMonomial b j).2 := by
    have hp := (pickedMonomial_admissible b j).2
    have hn := rrN_le_23 b
    omega
  simp only [rrChartEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet,
    Fin.val_mk,show (1:Nat)<9 by decide,dif_pos,show ¬(1:Nat)=2 by decide,
    show ¬(1:Nat)=3 by decide,or_self,if_false,show ¬(1:Nat)=6 by decide,
    show ¬(1:Nat)=7 by decide,show ¬(1:Nat)=0 by decide,if_true,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  change (if 23-((pickedMonomial b j).1+23-rrN b)-2*(pickedMonomial b j).2=h then _ else _) * _ = _
  rw [H]
  split_ifs <;> first | omega | simp [pickedMonomial]
theorem infinity_block_iff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (hu : u^3=2) (W : PowerSeries K) (hW : PowerSeries.constantCoeff W=u/2)
    (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    blockZero u i x y b v 1 ↔
      (PowerSeries.X : PowerSeries K)^(3*(b.1 1).val) ∣ infinityColumn b v W := by
  have hsel : rrSelectedRows b (1:Fin 9)=3*(b.1 1).val := rfl
  have hm : 3*(b.1 1).val≤3 := by have H := (b.1 1).isLt; omega
  have H := infinity_formal_close b v u W (infinity_const_close u hu W hW hc)
  have Hd := dvd_trans (pow_dvd_pow (PowerSeries.X : PowerSeries K) hm) H
  unfold blockZero
  rw [hsel]
  simp_rw [show (1:Fin 9).val=1 by decide,infinity_row_coeff u i x y b v]
  rw [←PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h; simpa only [sub_add_cancel] using dvd_add Hd h
  · intro h; simpa only [sub_sub_cancel] using dvd_sub h Hd
#print axioms infinity_row_coeff
#print axioms infinity_block_iff
end RR1296D3ActualInfinityBlock

