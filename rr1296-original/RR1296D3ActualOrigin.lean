import RR1296D3ActualNegQuadraticBlocks
namespace RR1296D3ActualOrigin
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualFixedActiveSections RR1296D3ActualFiniteSection RR1296D3QuarticJets RR1296D3Bridge
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem power_diff_dvd {R : Type*} [CommRing R] (D A B : R) (h : D ∣ A-B) (n : Nat) :
    D ∣ A^n-B^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show A^(k+1)-B^(k+1)=A*(A^k-B^k)+(A-B)*B^k by ring]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left h _)
theorem cube_close (Z : PowerSeries K) (c : K) (hc : c≠0)
    (hZ : PowerSeries.constantCoeff Z=c) (D : PowerSeries K)
    (hD : D ∣ Z^3-(PowerSeries.C c)^3) : D ∣ Z-PowerSeries.C c := by
  let U := Z^2+Z*PowerSeries.C c+(PowerSeries.C c)^2
  have hu : IsUnit U := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp only [U,map_add,map_mul,map_pow,hZ,PowerSeries.constantCoeff_C]
    rw [show c^2+c*c+c^2=3*c^2 by ring]
    exact (mul_ne_zero (by norm_num : (3:K)≠0) (pow_ne_zero _ hc)).isUnit
  have H : (Z-PowerSeries.C c)*U=Z^3-(PowerSeries.C c)^3 := by dsimp [U]; ring
  obtain ⟨e,he⟩ := hu
  have H' : Z-PowerSeries.C c=(Z^3-(PowerSeries.C c)^3)*(↑(e⁻¹) : PowerSeries K) := by
    rw [←H,←he,mul_assoc]
    simp
  rw [H']
  exact dvd_mul_of_dvd_left hD _
theorem origin_const_close (u : K) (hu : u^3=2) (Z : PowerSeries K)
    (hZ : PowerSeries.constantCoeff Z= -u/2)
    (hc : PowerSeries.C (4:K)*Z^3=localS (0:K)^6-1) :
    (PowerSeries.X : PowerSeries K)^3 ∣ Z-PowerSeries.C (-u/2) := by
  have hu0 : u≠0 := by intro H; rw [H] at hu; norm_num at hu
  have c3 : (-u/2)^3=(-1/4:K) := by rw [div_pow,neg_pow,hu]; norm_num
  apply cube_close Z (-u/2) (div_ne_zero (neg_ne_zero.mpr hu0) (by norm_num)) hZ
  have H : localS (0:K)=PowerSeries.X := by simp [localS]
  rw [H] at hc
  have Hc : Z^3-(PowerSeries.C (-u/2))^3=
      PowerSeries.C (1/4:K)*PowerSeries.X^6 := by
    have H4 : PowerSeries.C (1/4:K)*PowerSeries.C (4:K)=1 := by rw [←map_mul]; norm_num
    rw [←map_pow,c3]
    calc
      _ = (PowerSeries.C (1/4:K)*PowerSeries.C (4:K))*Z^3-PowerSeries.C (-1/4:K) := by rw [H4,one_mul]
      _ = _ := by rw [mul_assoc,hc,show (-1/4:K)=-(1/4) by ring,map_neg]; ring
  rw [Hc]
  refine ⟨PowerSeries.C (1/4:K)*PowerSeries.X^3,?_⟩
  ring
theorem origin_formal_close (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (u : K) (Z : PowerSeries K) (h : (PowerSeries.X : PowerSeries K)^3 ∣ Z-PowerSeries.C (-u/2)) :
    (PowerSeries.X : PowerSeries K)^3 ∣ fullFormalSection b v 0 Z-
       fullFormalSection b v 0 (PowerSeries.C (-u/2)) := by
  unfold fullFormalSection
  rw [←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (power_diff_dvd _ _ _ h _) _
theorem origin_row_coeff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (h : Nat) :
    (∑ j, rrChartEntry u i x y (rrN b) (0,h)
        ((rrMonomials (rrN b)).getD j.val (0,0))*v j)
      = PowerSeries.coeff h (fullFormalSection b v 0 (PowerSeries.C (-u/2))) := by
  unfold fullFormalSection
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have H : localS (0:K)=PowerSeries.X := by simp [localS]
  rw [H]
  rw [←map_pow,mul_comm (PowerSeries.C (v j)*PowerSeries.X^_) _,←mul_assoc,←map_mul]
  simp only [rrChartEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet,pickedMonomial,
    Fin.val_mk,show (0:Nat)<9 by decide,dif_pos,show ¬(0:Nat)=2 by decide,
    show ¬(0:Nat)=3 by decide,show ¬(0:Nat)=1 by decide,or_self,if_false,show ¬(0:Nat)=6 by decide,
    show ¬(0:Nat)=7 by decide,if_true,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  split_ifs <;> first | omega | simp
#print axioms origin_const_close
#print axioms origin_formal_close
#print axioms origin_row_coeff
end RR1296D3ActualOrigin

