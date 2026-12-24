import RR1296D4B2MasterModSample
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace RR1296D4B2SourceLocalRat
open RR1296D4B2MasterModSample
set_option maxHeartbeats 2500000
def good (x:ℚ):Prop:=(x.den:Sample)≠0
lemma good_dvd (x:ℚ)(d:Nat)(hd:x.den∣d)(h:(d:Sample)≠0):good x:=by
 obtain ⟨k,hk⟩:=hd
 intro hz
 apply h
 rw [hk,Nat.cast_mul,hz,zero_mul]
lemma good_mul (x y:ℚ)(hx:good x)(hy:good y):good (x*y):=by
 exact good_dvd _ _ (Rat.mul_den_dvd x y) (by simpa only [Nat.cast_mul] using mul_ne_zero hx hy)
lemma good_add (x y:ℚ)(hx:good x)(hy:good y):good (x+y):=by
 exact good_dvd _ _ (Rat.add_den_dvd x y) (by simpa only [Nat.cast_mul] using mul_ne_zero hx hy)
lemma good_neg (x:ℚ)(hx:good x):good (-x):=by simpa only [good,Rat.neg_den] using hx
lemma good_zero:good 0:=by unfold good;decide +kernel
lemma good_one:good 1:=by unfold good;decide +kernel
def localSubring : Subring ℚ where
 carrier:={x|good x}
 zero_mem':=good_zero
 one_mem':=good_one
 add_mem':=fun hx hy=>good_add _ _ hx hy
 mul_mem':=fun hx hy=>good_mul _ _ hx hy
 neg_mem':=fun hx=>good_neg _ hx
lemma num_id (x:ℚ):(x.num:ℚ)=x*(x.den:ℚ):=by
 have H:(x.den:ℚ)≠0:=by exact_mod_cast x.den_ne_zero
 exact (div_eq_iff H).mp (Rat.num_div_den x)
lemma modRat_mul (x y:ℚ)(hx:good x)(hy:good y):
 modRat (x*y)=modRat x*modRat y:=by
 have he:((x*y).num:ℚ)*(x.den:ℚ)*(y.den:ℚ)=(x.num:ℚ)*(y.num:ℚ)*((x*y).den:ℚ):=by
  rw [num_id (x*y),num_id x,num_id y]
  ring
 have hi:((x*y).num:ℤ)*(x.den:ℤ)*(y.den:ℤ)=(x.num:ℤ)*(y.num:ℤ)*((x*y).den:ℤ):=by exact_mod_cast he
 have hz:=congrArg (fun z:ℤ=>(z:Sample)) hi
 push_cast at hz
 have hxy:=good_mul x y hx hy
 unfold modRat
 unfold good at hx hy hxy
 field_simp [hx,hy,hxy]
 linear_combination hz
lemma modRat_add (x y:ℚ)(hx:good x)(hy:good y):
 modRat (x+y)=modRat x+modRat y:=by
 have he:((x+y).num:ℚ)*(x.den:ℚ)*(y.den:ℚ)=((x.num:ℚ)*(y.den:ℚ)+(y.num:ℚ)*(x.den:ℚ))*((x+y).den:ℚ):=by
  rw [num_id (x+y),num_id x,num_id y]
  ring
 have hi:((x+y).num:ℤ)*(x.den:ℤ)*(y.den:ℤ)=((x.num:ℤ)*(y.den:ℤ)+(y.num:ℤ)*(x.den:ℤ))*((x+y).den:ℤ):=by exact_mod_cast he
 have hz:=congrArg (fun z:ℤ=>(z:Sample)) hi
 push_cast at hz
 have hxy:=good_add x y hx hy
 unfold modRat
 unfold good at hx hy hxy
 field_simp [hx,hy,hxy]
 linear_combination hz
def reduction : localSubring→+*Sample where
 toFun:=fun x=>modRat x.val
 map_one':=by change modRat (1:ℚ)=1;decide +kernel
 map_zero':=by change modRat (0:ℚ)=0;decide +kernel
 map_mul':=fun x y=>modRat_mul x.val y.val x.property y.property
 map_add':=fun x y=>modRat_add x.val y.val x.property y.property
lemma good_inv_of_reduction (x:ℚ)(h:modRat x≠0):good x⁻¹:=by
 have hnum:(x.num:Sample)≠0:=by
  intro h0
  apply h
  simp [modRat,h0]
 unfold good
 rw [Rat.den_inv]
 split
 · norm_num
 · cases hn:x.num with
   | ofNat n=>simpa [hn] using hnum
   | negSucc n=>
     simp [hn,Int.cast_negSucc] at hnum ⊢
     intro hz
     apply hnum
     linear_combination -hz
lemma good_div_of_reduction (x y:ℚ)(hx:good x)(hy:modRat y≠0):good (x/y):=by
 rw [div_eq_mul_inv];exact good_mul _ _ hx (good_inv_of_reduction y hy)
#print axioms good_div_of_reduction
#print axioms reduction
#print axioms good_mul
#print axioms modRat_add
end RR1296D4B2SourceLocalRat



