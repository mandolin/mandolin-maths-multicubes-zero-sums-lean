import RR1296D4B2ActualTargetFMonic
import RR1296D4B2ActualTargetIdealEntry
namespace RR1296D4B2ActualFRootFromTarget
open Polynomial RR1296D4B2ActualTargetInterpolation RR1296D4B2ActualTargetIdealEntry
set_option maxHeartbeats 900000
lemma original_target_f_root (n:ℕ)(g f:ℤ[X])(hf:f=g^3-targetP)(t y H S Z E:ℤ)
 (hc:IsCoprime (n:ℤ) (6*H))
 (hgy:((g.eval t:ℤ):ZMod n)=(y:ZMod n))
 (hS:(S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))
 (hZ:(Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n))
 (hE:4*Z^3-S^6+H^6=(n:ℤ)*E):
 (n:ℤ)∣f.eval t:=by
 have hu:IsUnit ((6:ZMod n)*(H:ZMod n)):=by
  simpa only [Int.cast_mul,Int.cast_ofNat] using (ZMod.coe_int_isUnit_iff_isCoprime (6*H) n).mpr hc
 have h6:IsUnit (6:ZMod n):=isUnit_of_mul_isUnit_left hu
 have hH:IsUnit (H:ZMod n):=isUnit_of_mul_isUnit_right hu
 have h23:IsUnit ((2:ZMod n)*3):=by convert h6 using 1 <;> norm_num
 have h108:IsUnit (108:ZMod n):=by
  have E:=(isUnit_of_mul_isUnit_left h23).pow 2|>.mul ((isUnit_of_mul_isUnit_right h23).pow 3)
  convert E using 1 <;> norm_num
 have hU:IsUnit ((108:ZMod n)*(H:ZMod n)^6):=h108.mul (hH.pow 6)
 obtain ⟨u,hu0⟩:=isUnit_iff_exists_inv.mp hU
 have HE:=congrArg (fun a:ℤ=>(a:ZMod n)) hE
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sub,Int.cast_pow,ZMod.natCast_self,zero_mul] at HE
 have Hn:((n:ℤ):ZMod n)=0:=by simp
 rw [Hn,zero_mul] at HE
 have HH:=original_projective_target_to_polynomial_identity (H:ZMod n) (S:ZMod n) (Z:ZMod n) (t:ZMod n) (y:ZMod n) hS hZ
 rw [HE] at HH
 have hy:(y:ZMod n)^3=(targetP:(ZMod n)[X]).eval (t:ZMod n):=by
  apply sub_eq_zero.mp
  calc
   _=(((108:ZMod n)*(H:ZMod n)^6)*u)*((y:ZMod n)^3-(targetP:(ZMod n)[X]).eval (t:ZMod n)):=by rw [hu0,one_mul]
   _=u*(((108:ZMod n)*(H:ZMod n)^6)*((y:ZMod n)^3-(targetP:(ZMod n)[X]).eval (t:ZMod n))):=by ring
   _=0:=by rw [←HH,mul_zero]
 have HP:(targetP:ℤ[X]).map (Int.castRingHom (ZMod n))=targetP:=by simp [targetP]
 apply (CharP.intCast_eq_zero_iff (ZMod n) n (f.eval t)).mp
 have HG:(g.map (Int.castRingHom (ZMod n))).eval (t:ZMod n)=((g.eval t:ℤ):ZMod n):=eval_map_apply (Int.castRingHom (ZMod n)) t
 rw [hf,eval_source_f_mod,eval_sub,eval_pow,HG]
 rw [hgy,hy,sub_self]
#print axioms original_target_f_root
end RR1296D4B2ActualFRootFromTarget


