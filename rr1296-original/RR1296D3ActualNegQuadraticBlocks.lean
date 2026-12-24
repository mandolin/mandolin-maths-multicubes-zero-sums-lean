import RR1296D3ActualFixedActiveSections
import RR1296D3ActualRamifiedExistence
namespace RR1296D3ActualNegQuadraticBlocks
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualFixedActiveSections RR1296D3ActualRamifiedSection
open RR1296D3ActualRamifiedExistence RR1296D3LocalCurve RR1296D3Bridge RR1296D3G6
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
def ramifiedVanishing (a : K) (m : Nat) (p : ActualAffine K) : Prop :=
  ∀ S : PowerSeries K, PowerSeries.constantCoeff S=a →
    ∀ hc : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3,
      (PowerSeries.X : PowerSeries K)^m ∣ actualAffineToRamified S hc p
theorem actual_neg_block_one (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (S : PowerSeries K) (hS : PowerSeries.constantCoeff S= -1)
    (hc : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    blockZero u i x y b v (4:Fin 9) ↔
      (PowerSeries.X : PowerSeries K)^(b.2 0).val ∣ actualAffineToRamified S hc (actualColumnPoleSpaceEquiv b v).val := by
  obtain ⟨r,hr,hiff⟩ := formal_neg_full_series_actual_rows u i x y b v S hS (by norm_num)
    (by simpa only [map_ofNat] using hc) (RR1296D3RowLength.actual_rows_length b)
  have hsel : rrSelectedRows b (4:Fin 9)=(b.2 0).val := branchNeg_selected_eq b
  rw [actual_column_ramified_eval,←hiff]
  constructor
  · intro H h
    have hlt : h.val<rrSelectedRows b (4:Fin 9) := by
      rw [hsel]; exact h.isLt
    simpa only [blockZero, Matrix.mulVec,dotProduct,rrChartMatrix,hr,
      show (4:Fin 9).val=4 by decide] using H h.val hlt
  · intro H h hh
    have hlt : h<(b.2 0).val := by rwa [hsel] at hh
    let k : Fin (b.2 0).val := ⟨h,hlt⟩
    simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,hr,
      show (4:Fin 9).val=4 by decide] using H k
theorem actual_neg_block_iff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) :
    blockZero u i x y b v (4:Fin 9) ↔
      ramifiedVanishing (-1) (b.2 0).val (actualColumnPoleSpaceEquiv b v).val := by
  constructor
  · intro H S hS hc
    exact (actual_neg_block_one u i x y b v S hS hc).mp H
  · intro H
    obtain ⟨S,hS,hc⟩ := actual_ramified_branch_exists (-1:K) (by norm_num)
    exact (actual_neg_block_one u i x y b v S hS hc).mpr (H S hS hc)
theorem actual_quadratic_block_pair_one (u i a a' : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (S S' : PowerSeries K) (hS : PowerSeries.constantCoeff S=a) (hS' : PowerSeries.constantCoeff S'=a')
    (hq : a^2+a+1=0) (hq' : a'^2+a'+1=0) (hne : a≠a')
    (hc : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3)
    (hc' : S'^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    blockZero u i x y b v (5:Fin 9) ↔
      (PowerSeries.X : PowerSeries K)^(b.2 1).val ∣ actualAffineToRamified S hc (actualColumnPoleSpaceEquiv b v).val ∧
      (PowerSeries.X : PowerSeries K)^(b.2 1).val ∣ actualAffineToRamified S' hc' (actualColumnPoleSpaceEquiv b v).val := by
  obtain ⟨r,hr,hiff⟩ := g6_full_formal_rows u i a a' x y b v S S' hS hS' hq hq' hne (by norm_num)
    (by simpa only [map_ofNat] using hc) (by simpa only [map_ofNat] using hc') (RR1296D3RowLength.actual_rows_length b)
  have hsel : rrSelectedRows b (5:Fin 9)=2*(b.2 1).val := g6_selected_eq b
  rw [actual_column_ramified_eval,actual_column_ramified_eval,←hiff]
  constructor
  · intro H h k
    have hlt : 2*h.val+k.val<rrSelectedRows b (5:Fin 9) := by rw [hsel]; omega
    simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,hr,
      show (5:Fin 9).val=5 by decide] using H _ hlt
  · intro H h hh
    have hq : h/2 < (b.2 1).val := by rw [hsel] at hh; omega
    let k : Fin (b.2 1).val := ⟨h/2,hq⟩
    let l : Fin 2 := ⟨h%2,by omega⟩
    have he : 2*k.val+l.val=h := by dsimp [k,l]; omega
    simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,hr,he,
      show (5:Fin 9).val=5 by decide] using H k l
#print axioms actual_neg_block_iff
#print axioms actual_quadratic_block_pair_one
end RR1296D3ActualNegQuadraticBlocks


