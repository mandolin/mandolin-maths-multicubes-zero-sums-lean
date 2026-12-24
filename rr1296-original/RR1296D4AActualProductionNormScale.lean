import RR1296D4AResidualUniqueScaling
import D6ActualActive
import D6ActualLowerTerminal
namespace RR1296D4AActualProductionNormScale
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AActualSectionNorm RR1296D4AResidualGraph
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def sigToS : K[X] := C (1/2:K)*X
noncomputable def physicalA (p : ActualAffine K) := (normalEquiv p 0).comp sigToS
noncomputable def physicalB (p : ActualAffine K) := C (1/32:K)*(normalEquiv p 1).comp sigToS
noncomputable def physicalC (p : ActualAffine K) := C (1/1024:K)*(normalEquiv p 2).comp sigToS
theorem actual_curve_P_source :
    GammaActualLowerTerminal.P (K:=K) = C (32^3:K)*(rrBottom (K:=K)).comp sigToS := by
  unfold GammaActualLowerTerminal.P rrBottom sigToS
  simp only [mul_comp,sub_comp,pow_comp,C_comp,X_comp,one_comp]
  have h1 : C (32^3:K)*C (1/4:K)=C (8192:K) := by rw [←map_mul]; norm_num
  have h2 : C (8192:K)*C (1/2:K)^6=C (128:K) := by rw [←map_pow,←map_mul]; norm_num
  rw [←mul_assoc,h1,mul_pow,mul_sub,←mul_assoc,h2,mul_one,C_ofNat,C_ofNat]
theorem actual_production_norm_scale (p : ActualAffine K) :
    GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (physicalA p) (physicalB p) (physicalC p)
      = (sectionNorm p).comp sigToS := by
  unfold GammaActualActiveFloor.norm3 physicalA physicalB physicalC sectionNorm
  rw [actual_curve_P_source]
  simp only [add_comp,sub_comp,mul_comp,pow_comp,ofNat_comp]
  have h1 : C (32^3:K)*C (1/32:K)^3=(1:K[X]) := by rw [←map_pow,←map_mul]; norm_num
  have h2 : C (32^3:K)^2*C (1/1024:K)^3=(1:K[X]) := by rw [←map_pow,←map_pow,←map_mul]; norm_num
  have h3 : C (32^3:K)*C (1/32:K)*C (1/1024:K)=(1:K[X]) := by rw [←map_mul,←map_mul]; norm_num
  linear_combination (rrBottom.comp sigToS)*(normalEquiv p 1).comp sigToS^3*h1 +
    (rrBottom.comp sigToS)^2*(normalEquiv p 2).comp sigToS^3*h2 -
    3*(rrBottom.comp sigToS)*(normalEquiv p 0).comp sigToS*(normalEquiv p 1).comp sigToS*(normalEquiv p 2).comp sigToS*h3
theorem actual_production_uv_scale (p : ActualAffine K) :
    GammaActualLowerTerminal.P*(physicalC p)^2-physicalA p*physicalB p
      = C (1/32:K)*(sectionU p).comp sigToS ∧
    (physicalB p)^2-physicalA p*physicalC p
      = C (1/1024:K)*(sectionV p).comp sigToS := by
  unfold physicalA physicalB physicalC sectionU sectionV
  rw [actual_curve_P_source]
  simp only [sub_comp,mul_comp,pow_comp]
  have h1 : C (32^3:K)*C (1/1024:K)^2=C (1/32:K) := by rw [←map_pow,←map_mul]; norm_num
  have h2 : C (1/32:K)^2=C (1/1024:K) := by rw [←map_pow]; norm_num
  constructor
  · linear_combination (rrBottom.comp sigToS)*((normalEquiv p 2).comp sigToS)^2*h1
  · linear_combination ((normalEquiv p 1).comp sigToS)^2*h2
#print axioms actual_curve_P_source
#print axioms actual_production_norm_scale
#print axioms actual_production_uv_scale
end RR1296D4AActualProductionNormScale

