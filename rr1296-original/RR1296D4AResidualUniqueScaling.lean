import RR1296D4AResidualRecovery
namespace RR1296D4AResidualUniqueScaling
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AResidualGraph RR1296D4AResidualRecovery
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem residual_remainder_unique (D U V Y Z : K[X]) (hc : IsCoprime D V) (hm : D.Monic)
    (hd : D.natDegree=9) (hy : Y.natDegree<9) (hz : Z.natDegree<9)
    (hY : D∣V*Y-U) (hZ : D∣V*Z-U) : Y=Z := by
  have h := dvd_sub hY hZ
  have h' : D∣V*(Y-Z) := by
    convert h using 1 <;> ring
  have h'' := hc.dvd_of_dvd_mul_left h'
  by_contra hn
  exact hm.not_dvd_of_natDegree_lt (sub_ne_zero.mpr hn)
    (by rw [hd]; exact (natDegree_sub_le Y Z).trans_lt (max_lt hy hz)) h''
noncomputable def residualDbar (D : K[X]) := C ((18:K)^9)⁻¹ * D.comp (1+C 18*X)
noncomputable def residualYbar (Y : K[X]) := C (3:K)⁻¹ * Y.comp (1+C 18*X)
noncomputable def physicalDs (D : K[X]) := C ((2:K)^9) * D.comp (C (1/2:K)*X)
noncomputable def physicalZs (Y : K[X]) := C (32:K)*Y.comp (C (1/2:K)*X)
theorem actual_residual_scaling (D Y : K[X]) :
    residualDbar D = C ((36:K)^9)⁻¹*(physicalDs D).comp (2+C 36*X) ∧
    residualYbar Y = C (96:K)⁻¹*(physicalZs Y).comp (2+C 36*X) := by
  have H : (C (1/2:K)*X).comp (2+C 36*X)=1+C 18*X := by
    simp only [mul_comp,C_comp,X_comp]
    rw [mul_add,←map_ofNat C 2,←C_mul,←mul_assoc,←C_mul]
    norm_num
  constructor
  · unfold residualDbar physicalDs
    rw [mul_comp,C_comp,comp_assoc,H,←mul_assoc,←map_mul]
    congr 1
    congr 1
    norm_num
  · unfold residualYbar physicalZs
    rw [mul_comp,C_comp,comp_assoc,H,←mul_assoc,←map_mul]
    congr 1
    congr 1
    norm_num
theorem actual_residual_scaled_root (D Y : K[X]) (t z : K)
    (hd : D.eval (1+18*t)=0) (hy : Y.eval (1+18*t)=z) :
    (residualDbar D).eval t=0 ∧ (residualYbar Y).eval t=z/3 := by
  constructor
  · simp [residualDbar,eval_comp,hd]
  · simp only [residualYbar,eval_mul,eval_C,eval_comp,eval_add,eval_one,eval_X,div_eq_mul_inv]
    rw [hy]
    ring
#print axioms residual_remainder_unique
#print axioms actual_residual_scaling
#print axioms actual_residual_scaled_root
end RR1296D4AResidualUniqueScaling

