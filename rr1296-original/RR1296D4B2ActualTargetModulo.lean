import RR1296D4B2ActualTargetInterpolation
import Mathlib.Data.ZMod.Units
namespace RR1296D4B2ActualTargetModulo
open Polynomial RR1296D4B2ActualTargetInterpolation
variable {K : Type*} [CommRing K]
theorem target_modular_normalization (H S Z : K) (hH : IsUnit H) (hu2 : IsUnit (2:K)) (hu3 : IsUnit (3:K))
    (h : 4*Z^3-S^6+H^6=0) : ∃ t y : K, S=H*(1+18*t) ∧ Z=3*H^2*y ∧ y^3=(targetP : K[X]).eval t := by
  have hu18 : IsUnit (18:K) := by have E := hu2.mul (hu3.pow 2); convert E using 1 <;> norm_num
  have hu108 : IsUnit (108:K) := by have E := (hu2.pow 2).mul (hu3.pow 3); convert E using 1 <;> norm_num
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hH
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu18
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp hu3
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hu108
  let t := (a*S-1)*b
  let y := a^2*Z*c
  have hs : S=H*(1+18*t) := by
    change S=H*(1+18*((a*S-1)*b))
    symm
    calc H*(1+18*((a*S-1)*b)) = H*(1+(18*b)*(a*S-1)) := by ring
      _ = H*(a*S) := by rw [hb,one_mul]; ring
      _ = S := by rw [←mul_assoc,ha,one_mul]
  have hz : Z=3*H^2*y := by
    change Z=3*H^2*(a^2*Z*c)
    symm
    calc 3*H^2*(a^2*Z*c) = (3*c)*(H*a)^2*Z := by ring
      _ = Z := by rw [hc,ha,one_pow,one_mul,one_mul]
  refine ⟨t,y,hs,hz,?_⟩
  have H0 := original_projective_target_to_polynomial_identity H S Z t y hs hz
  rw [h] at H0
  apply sub_eq_zero.mp
  calc y^3-(targetP:K[X]).eval t = (108*d)*(H*a)^6*(y^3-(targetP:K[X]).eval t) := by rw [hd,ha,one_pow,one_mul,one_mul]
    _ = (d*a^6)*(108*H^6*(y^3-(targetP:K[X]).eval t)) := by ring
    _ = 0 := by rw [←H0,mul_zero]
theorem actual_ZMod_target_normalizes (n : ℕ) (H S Z : ℤ) (hc : IsCoprime (n:ℤ) (6*H))
    (h : (4:ZMod n)*(Z:ZMod n)^3-(S:ZMod n)^6+(H:ZMod n)^6=0) :
    ∃ t y : ZMod n, (S:ZMod n)=(H:ZMod n)*(1+18*t) ∧ (Z:ZMod n)=3*(H:ZMod n)^2*y ∧
      y^3=(targetP : (ZMod n)[X]).eval t := by
  have hu : IsUnit ((6:ZMod n)*(H:ZMod n)) := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using (ZMod.coe_int_isUnit_iff_isCoprime (6*H) n).mpr hc
  have hu6 : IsUnit (6:ZMod n) := isUnit_of_mul_isUnit_left hu
  have hu23 : IsUnit ((2:ZMod n)*3) := by convert hu6 using 1 <;> norm_num
  exact target_modular_normalization _ _ _ (isUnit_of_mul_isUnit_right hu) (isUnit_of_mul_isUnit_left hu23) (isUnit_of_mul_isUnit_right hu23) h
#print axioms target_modular_normalization
#print axioms actual_ZMod_target_normalizes
end RR1296D4B2ActualTargetModulo
