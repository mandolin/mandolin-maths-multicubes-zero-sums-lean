import RR1296D3ActualOrigin
namespace RR1296D3ActualOriginInfinityBlocks
open Polynomial D3Isolated RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualFixedActiveSections RR1296D3ActualFiniteSection RR1296D3QuarticJets RR1296D3Bridge
open RR1296D3ActualOrigin RR1296D3ActualMonomialBasis RR1296D3ActualBoundedNormalForm
open RR1296D3ActualColumnSection RR1296D3InfinityFormalSection RR1296D3InfinityAffineMap
open RR1296D3InfinityAffineRaw RR1296D3InfinityPoleIff RR1296D3InfinityLaurent
open scoped BigOperators Matrix LaurentSeries
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem origin_block_iff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (hu : u^3=2) (Z : PowerSeries K) (hZ : PowerSeries.constantCoeff Z= -u/2)
    (hc : PowerSeries.C (4:K)*Z^3=localS (0:K)^6-1) :
    blockZero u i x y b v 0 ↔
      (PowerSeries.X : PowerSeries K)^(3*(b.1 0).val) ∣
        actualAffineToFinite 0 Z hc (actualColumnPoleSpaceEquiv b v).val := by
  have hsel : rrSelectedRows b (0:Fin 9)=3*(b.1 0).val := rfl
  have hm : 3*(b.1 0).val≤3 := by have H := (b.1 0).isLt; omega
  have H := origin_formal_close b v u Z (origin_const_close u hu Z hZ hc)
  have Hd := dvd_trans (pow_dvd_pow (PowerSeries.X : PowerSeries K) hm) H
  rw [actual_column_finite_eval]
  unfold blockZero
  rw [hsel]
  simp_rw [show (0:Fin 9).val=0 by decide,origin_row_coeff u i x y b v]
  rw [←PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h; simpa only [sub_add_cancel] using dvd_add Hd h
  · intro h; simpa only [sub_sub_cancel] using dvd_sub h Hd

theorem rrN_le_23 (b : RRLabel) : rrN b≤23 := by
  have h0 := (b.1 0).isLt
  have h1 := (b.1 1).isLt
  have h2 := (b.1 2).isLt
  have h3 := (b.1 3).isLt
  have h4 := (b.2 0).isLt
  have h5 := (b.2 1).isLt
  have h6 := (b.2 2).isLt
  have h7 := (b.2 3).isLt
  simp [rrN,rrWeight,Multicubes.rrN,Multicubes.rrWeight,Fin.sum_univ_four]
  omega
noncomputable def infinityColumn (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (W : PowerSeries K) : PowerSeries K :=
  ∑ j, PowerSeries.C (v j) * PowerSeries.X^(rrN b-(pickedMonomial b j).1-2*(pickedMonomial b j).2) *
    W^(pickedMonomial b j).2
theorem infinityColumn_eq_normalized (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (W : PowerSeries K) :
    infinityColumn b v W=normalizedAt (rrN b) (actualCappedEquiv b v).val W := by
  classical
  unfold infinityColumn normalizedAt
  symm
  rw [← Fintype.sum_sigma']
  let e := (monomialPairEquiv (rrN b) (actual_rrN_bound b)).trans (actualMonomialEquiv b).symm
  apply Fintype.sum_equiv e
  intro s
  have H : pickedMonomial b (e s) = (s.2.val,s.1.val) := by
    have h := congrArg Subtype.val ((actualMonomialEquiv b).apply_symm_apply
      (monomialPairEquiv (rrN b) (actual_rrN_bound b) s))
    exact h
  rw [H]
  change PowerSeries.C ((boundedPolys (rrN b) (actual_rrN_bound b)
    (fun a => v ((actualMonomialEquiv b).symm a)) s.1).coeff s.2.val) * _ * _ = _
  rw [boundedPolys_coeff_in]
  have he : rrN b-2*s.1.val-s.2.val=rrN b-s.2.val-2*s.1.val := by omega
  rw [he]
  rfl
theorem infinityColumn_actual_normalization (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    HahnSeries.single (rrN b : ℤ) (1:K) *
      actualAffineToLaurent W hc (actualColumnPoleSpaceEquiv b v).val =
        (infinityColumn b v W : LaurentSeries K) := by
  have hp : capped (rrN b) (actualCappedEquiv b v).val := (actualCappedEquiv b v).property
  change _ * actualAffineToLaurent W hc ((normalEquiv (K:=K)).symm (actualCappedEquiv b v).val)=_
  rw [actual_map_eq_raw _ (actual_rrN_bound b) _ hp, normalization _ (actual_rrN_bound b),infinityColumn_eq_normalized]
#print axioms origin_block_iff
#print axioms infinityColumn_actual_normalization
end RR1296D3ActualOriginInfinityBlocks
