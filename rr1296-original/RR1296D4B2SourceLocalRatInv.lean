import RR1296D4B2SourceLocalRat
namespace RR1296D4B2SourceLocalRatInv
open RR1296D4B2SourceLocalRat RR1296D4B2MasterModSample
set_option maxHeartbeats 1000000
lemma modRat_zero:modRat 0=0:=by decide +kernel
lemma modRat_one:modRat 1=1:=by decide +kernel
lemma modRat_neg (x:ℚ)(hx:good x):modRat (-x)= -modRat x:=by
 have H:=modRat_add x (-x) hx (good_neg x hx)
 rw [add_neg_cancel,modRat_zero] at H
 linear_combination -H
lemma modRat_sub (x y:ℚ)(hx:good x)(hy:good y):modRat (x-y)=modRat x-modRat y:=by
 rw [sub_eq_add_neg,modRat_add x (-y) hx (good_neg y hy),modRat_neg y hy,sub_eq_add_neg]
lemma modRat_inv (x:ℚ)(hx:good x)(h:modRat x≠0):modRat x⁻¹=(modRat x)⁻¹:=by
 have hn:x≠0:=by intro hz;subst x;exact h modRat_zero
 have H:=modRat_mul x x⁻¹ hx (good_inv_of_reduction x h)
 rw [mul_inv_cancel₀ hn,modRat_one] at H
 apply (mul_left_cancel₀ h)
 rw [mul_inv_cancel₀ h]
 exact H.symm
lemma modRat_div (x y:ℚ)(hx:good x)(hy:good y)(h:modRat y≠0):modRat (x/y)=modRat x/modRat y:=by
 rw [div_eq_mul_inv,modRat_mul x y⁻¹ hx (good_inv_of_reduction y h),modRat_inv y hy h,div_eq_mul_inv]
#print axioms modRat_div
end RR1296D4B2SourceLocalRatInv

