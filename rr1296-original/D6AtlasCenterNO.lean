import D6Tag1DnormPhysicalAll
namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
lemma err_prefix_same (t δ n:Nat→S)(a b d:Nat)(h:∀ j<d,a.testBit j=b.testBit j) :
  maskErr t δ n d a=maskErr t δ n d b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [maskErr,maskErr,h d (Nat.lt_succ_self d)]
    have hh:∀ j<d,a.testBit j=b.testBit j:=fun j hj=>h j (Nat.lt_trans hj (Nat.lt_succ_self d))
    rw [ih hh]
    change (if b.testBit d then extendErr _ _ (maskPrefix t d a) _ else _) =
      (if b.testBit d then extendErr _ _ (maskPrefix t d b) _ else _)
    rw [prefix_same _ _ _ _ hh]
def errBilinear (t δ n:Nat→S)(k:Nat)(A B:Fin (2^k)→S):S :=
 ∑ i,∑ j,A i*B j*(maskErr t δ n k (i.val &&& j.val)*maskPrefix t k (i.val ^^^ j.val))
lemma err_square (t δ n:Nat→S)(k:Nat)(A:Fin (2^k)→S):
   errAt t δ n k A=errBilinear t δ n k A A := by
  unfold errAt errBilinear
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h:(andMask k i j).val=0
  · simp [h,andMask,show i.val &&& j.val=0 from h,maskErr_zero]
  · simp [andMask,xorMask,show i.val &&& j.val≠0 from h]
def loFin (k:Nat)(i:Fin (2^k)):Fin (2^(k+1)) := Fin.cast (splitEq k).symm (Fin.castAdd (2^k) i)
def hiFin (k:Nat)(i:Fin (2^k)):Fin (2^(k+1)) := Fin.cast (splitEq k).symm (Fin.natAdd (2^k) i)
lemma lo_val (k:Nat)(i:Fin (2^k)) : (loFin k i).val=i.val := rfl
lemma hi_val (k:Nat)(i:Fin (2^k)) : (hiFin k i).val=2^k+i.val := rfl
lemma high_bit (k:Nat)(i:Fin (2^k)) : (hiFin k i).val.testBit k=true := by
  rw [hi_val,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow i.isLt]; rfl
lemma low_bit (k:Nat)(i:Fin (2^k)) : (loFin k i).val.testBit k=false := Nat.testBit_lt_two_pow i.isLt
lemma lower_bit (k:Nat)(i:Fin (2^k))(j:Nat)(hj:j<k):
    (hiFin k i).val.testBit j=i.val.testBit j := by
  rw [hi_val,Nat.testBit_two_pow_add_gt hj]
def flagFin (k:Nat)(a:Bool)(i:Fin (2^k)):Fin (2^(k+1)) := if a then hiFin k i else loFin k i
lemma flag_top (k:Nat)(a:Bool)(i:Fin (2^k)):(flagFin k a i).val.testBit k=a := by
  cases a <;> simp [flagFin,high_bit,low_bit]
lemma flag_low (k:Nat)(a:Bool)(i:Fin (2^k))(j:Nat)(hj:j<k):
    (flagFin k a i).val.testBit j=i.val.testBit j := by
  cases a <;> simp [flagFin,lo_val,lower_bit _ _ _ hj]
def errK (t δ n:Nat→S)(k:Nat)(i j:Fin (2^k)):S :=
 maskErr t δ n k (i.val &&& j.val)*maskPrefix t k (i.val ^^^ j.val)
lemma errK_step (t δ n:Nat→S)(k:Nat)(a b:Bool)(i j:Fin (2^k)):
  errK t δ n (k+1) (flagFin k a i) (flagFin k b j) =
    if a && b then δ k*errK t δ n k i j+n k*maskPrefix t k i.val*maskPrefix t k j.val
    else if Bool.xor a b then t k*errK t δ n k i j else errK t δ n k i j := by
  let I:=flagFin k a i
  let J:=flagFin k b j
  have hAnd:∀ q<k,(I.val &&& J.val).testBit q=(i.val &&& j.val).testBit q := by
    intro q hq; simp [I,J,Nat.testBit_and,flag_low _ _ _ _ hq]
  have hXor:∀ q<k,(I.val ^^^ J.val).testBit q=(i.val ^^^ j.val).testBit q := by
    intro q hq; simp [I,J,Nat.testBit_xor,flag_low _ _ _ _ hq]
  have hAndTop:(I.val &&& J.val).testBit k=(a&&b) := by simp [I,J,Nat.testBit_and,flag_top]
  have hXorTop:(I.val ^^^ J.val).testBit k=Bool.xor a b := by simp [I,J,Nat.testBit_xor,flag_top]
  change errK t δ n (k+1) I J=_
  unfold errK
  rw [maskErr,prefix_next,hAndTop,hXorTop]
  have hf : (List.range k).foldl (fun p j=>if (I.val &&& J.val).testBit j then p*t j else p) 1=maskPrefix t k (i.val &&& j.val) := prefix_same t _ _ _ hAnd
  rw [err_prefix_same t δ n _ _ _ hAnd,hf,prefix_same t _ _ _ hXor]
  cases a <;> cases b <;> simp [Bool.xor,extendErr]
  · ring
  · ring
  · linear_combination -(n k) * (prefix_tau_mul t i.val j.val k)
lemma split_sum (k:Nat)(f:Fin (2^(k+1))→S) :
    (∑ i,f i)= (∑ i,f (flagFin k false i))+(∑ i,f (flagFin k true i)) := by
  calc
    _=∑ i:Fin (2^k+2^k),f (Fin.cast (splitEq k).symm i) := by
      apply Fintype.sum_equiv (finCongr (splitEq k)); intro i; simp
    _=_ := by rw [Fin.sum_univ_add]; rfl
lemma err_bsplit (t δ n:Nat→S)(k:Nat)(A B:Fin (2^(k+1))→S):
  errBilinear t δ n (k+1) A B=
    errBilinear t δ n k (lower k A) (lower k B)+
    t k*(errBilinear t δ n k (lower k A) (upper k B)+errBilinear t δ n k (upper k A) (lower k B))+
    δ k*errBilinear t δ n k (upper k A) (upper k B)+
    n k*devAt t k (upper k A)*devAt t k (upper k B) := by
  change (∑ i,∑ j,A i*B j*errK t δ n (k+1) i j)=_
  simp_rw [split_sum k,errK_step]
  simp [Bool.xor,flagFin,Finset.sum_add_distrib]
  -- use equalities of four quadrants; outer sums stay opaque
  change ((∑ i,∑ j,lower k A i*lower k B j*errK t δ n k i j)+
    (∑ i,∑ j,lower k A i*upper k B j*(t k*errK t δ n k i j)))+
    ((∑ i,∑ j,upper k A i*lower k B j*(t k*errK t δ n k i j))+
    (∑ i,∑ j,upper k A i*upper k B j*(δ k*errK t δ n k i j+n k*maskPrefix t k i.val*maskPrefix t k j.val)))=_
  have hscale (z:S)(X Y:Fin (2^k)→S):
      (∑ i,∑ j,X i*Y j*(z*errK t δ n k i j))=z*errBilinear t δ n k X Y := by
    unfold errBilinear errK
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hscale,hscale]
  have hlast :
    (∑ i,∑ j,upper k A i*upper k B j*(δ k*errK t δ n k i j+n k*maskPrefix t k i.val*maskPrefix t k j.val))=
      δ k*errBilinear t δ n k (upper k A) (upper k B)+n k*devAt t k (upper k A)*devAt t k (upper k B) := by
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [hscale]
    congr 1
    unfold devAt
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hlast]
  change (errBilinear t δ n k (lower k A) (lower k B)+t k*errBilinear t δ n k (lower k A) (upper k B))+(t k*errBilinear t δ n k (upper k A) (lower k B)+(δ k*errBilinear t δ n k (upper k A) (upper k B)+n k*devAt t k (upper k A)*devAt t k (upper k B))) = _
  ring
lemma flag_eq_iff (k:Nat)(a b:Bool)(i j:Fin (2^k)):
   flagFin k a i=flagFin k b j ↔ a=b∧i=j := by
  constructor
  · intro h
    have hab := congrArg (fun x:Fin (2^(k+1))=>x.val.testBit k) h
    simp only [flag_top] at hab
    refine ⟨hab,?_⟩
    subst b
    apply Fin.ext
    cases a <;> simp [flagFin,loFin,hiFin,Fin.ext_iff] at h <;> omega
  · rintro ⟨rfl,rfl⟩; rfl
lemma xor_flag (k:Nat)(a b:Bool)(i j:Fin (2^k)):
  xorMask (k+1) (flagFin k a i) (flagFin k b j)=flagFin k (a^^b) (xorMask k i j) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq:q<k
  · simp [xorMask,Nat.testBit_xor,flag_low _ _ _ _ hq]
  by_cases hq':q=k
  · subst q; simp [xorMask,Nat.testBit_xor,flag_top]
  have hle : k+1≤q := by omega
  have hpow : 2^(k+1)≤2^q := Nat.pow_le_pow_right (by decide) hle
  have h1 : (xorMask (k+1) (flagFin k a i) (flagFin k b j)).val < 2^q :=
    lt_of_lt_of_le (Fin.isLt _) hpow
  have h2 : (flagFin k (a^^b) (xorMask k i j)).val < 2^q :=
    lt_of_lt_of_le (Fin.isLt _) hpow
  rw [Nat.testBit_lt_two_pow h1,Nat.testBit_lt_two_pow h2]
lemma and_prefix_flag (d:Nat→S)(k:Nat)(a b:Bool)(i j:Fin (2^k)):
 maskPrefix d (k+1) ((flagFin k a i).val &&& (flagFin k b j).val)=
  if a&&b then maskPrefix d k (i.val &&& j.val)*d k else maskPrefix d k (i.val &&& j.val) := by
  rw [prefix_next]
  simp only [Nat.testBit_and,flag_top]
  rw [prefix_same d ((flagFin k a i).val &&& (flagFin k b j).val) (i.val &&& j.val) k (by intro q hq; simp [Nat.testBit_and,flag_low _ _ _ _ hq])]
def mulK (d:Nat→S)(k:Nat)(i j m:Fin (2^k)):S :=
  if xorMask k i j=m then maskPrefix d k (i.val &&& j.val) else 0
lemma mulK_step (d:Nat→S)(k:Nat)(a b c:Bool)(i j m:Fin (2^k)):
  mulK d (k+1) (flagFin k a i) (flagFin k b j) (flagFin k c m)=
    if (a^^b)=c then (if a&&b then d k else 1)*mulK d k i j m else 0 := by
  unfold mulK
  rw [xor_flag,and_prefix_flag]
  simp only [flag_eq_iff]
  cases a <;> cases b <;> cases c <;> by_cases h:xorMask k i j=m <;> simp [h,Bool.xor,mul_comm]
def mulAt (d:Nat→S)(k:Nat)(A B:Fin (2^k)→S):Fin (2^k)→S:=
  fun m=>∑ i,∑ j,A i*B j*mulK d k i j m
lemma sq_is_mul (d:Nat→S)(k:Nat)(A:Fin (2^k)→S):sqAt d k A=mulAt d k A A := by
  funext m; unfold sqAt xorSlots mulAt mulK
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h:xorMask k i j=m <;> simp [h,andMask]
lemma mul_lower (d:Nat→S)(k:Nat)(A B:Fin (2^(k+1))→S):
  lower k (mulAt d (k+1) A B)=mulAt d k (lower k A) (lower k B)+d k • mulAt d k (upper k A) (upper k B) := by
  funext m
  change (∑ i,∑ j,A i*B j*mulK d (k+1) i j (flagFin k false m))=_
  simp_rw [split_sum k,mulK_step]
  simp [Bool.xor,flagFin,Finset.sum_add_distrib]
  change (∑ i,∑ j,lower k A i*lower k B j*mulK d k i j m)+(∑ i,∑ j,upper k A i*upper k B j*(d k*mulK d k i j m))=_
  unfold mulAt
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
lemma mul_upper (d:Nat→S)(k:Nat)(A B:Fin (2^(k+1))→S):
  upper k (mulAt d (k+1) A B)=mulAt d k (lower k A) (upper k B)+mulAt d k (upper k A) (lower k B) := by
  funext m
  change (∑ i,∑ j,A i*B j*mulK d (k+1) i j (flagFin k true m))=_
  simp_rw [split_sum k,mulK_step]
  simp [Bool.xor,flagFin,Finset.sum_add_distrib,mulAt,lower,upper,loFin,hiFin]
#print axioms sq_is_mul
#print axioms mul_lower
#print axioms mul_upper
#print axioms mulK_step
#print axioms err_bsplit
#print axioms errK_step
#print axioms err_prefix_same
#print axioms err_square
#print axioms high_bit
end D6Tag1DnormActual
namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
def Arr (S:Type*) (k:Nat):=Fin (2^k)→S
def join (k:Nat)(A B:Fin (2^k)→S):Fin (2^(k+1))→S :=
  fun i=>if h:i.val<2^k then A ⟨i.val,h⟩ else B ⟨i.val-2^k,by
    have hi : i.val<2^k+2^k := by simpa only [←splitEq] using i.isLt
    omega⟩
lemma lower_join (k:Nat)(A B:Fin (2^k)→S):lower k (join k A B)=A := by
  funext i; unfold lower join
  simp [i.isLt]
lemma upper_join (k:Nat)(A B:Fin (2^k)→S):upper k (join k A B)=B := by
  funext i; unfold upper join
  simp [show ¬2^k+i.val<2^k by omega]
lemma join_split (k:Nat)(A:Fin (2^(k+1))→S):join k (lower k A) (upper k A)=A := by
  funext i; unfold join lower upper
  split_ifs with h
  · congr 1
  · congr 1; apply Fin.ext; simp; omega
lemma split_inj (k:Nat)(A B:Fin (2^(k+1))→S)
  (hL:lower k A=lower k B)(hU:upper k A=upper k B):A=B := by
  rw [←join_split k A,hL,hU,join_split]
def centerEmbed (h:S): (k:Nat)→(Fin (2^k)→S)→(Fin (2^k)→S)
 | 0,V=>V
 | k+1,V=>join k (centerEmbed h k (lower k V)+h • centerEmbed h k (upper k V)) (h • centerEmbed h k (upper k V))
lemma emb_low (h:S)(k:Nat)(V:Fin (2^(k+1))→S) :
  lower k (centerEmbed h (k+1) V)=centerEmbed h k (lower k V)+h • centerEmbed h k (upper k V) := by
  rw [centerEmbed,lower_join]
lemma emb_high (h:S)(k:Nat)(V:Fin (2^(k+1))→S) :
  upper k (centerEmbed h (k+1) V)=h • centerEmbed h k (upper k V) := by rw [centerEmbed,upper_join]
lemma emb_add (h:S)(k:Nat)(A B:Fin (2^k)→S) :
 centerEmbed h k (A+B)=centerEmbed h k A+centerEmbed h k B := by
 induction k with
 | zero => rfl
 | succ k ih =>
   apply split_inj k
   · change lower k (centerEmbed h (k+1) (A+B))=lower k (centerEmbed h (k+1) A)+lower k (centerEmbed h (k+1) B)
     rw [emb_low,emb_low,emb_low]
     change centerEmbed h k (lower k A+lower k B)+h • centerEmbed h k (upper k A+upper k B)=_
     rw [ih,ih]
     funext i; simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
   · change upper k (centerEmbed h (k+1) (A+B))=upper k (centerEmbed h (k+1) A)+upper k (centerEmbed h (k+1) B)
     rw [emb_high,emb_high,emb_high]
     change h • centerEmbed h k (upper k A+upper k B)=_
     rw [ih]
     funext i; simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
lemma emb_smul (h c:S)(k:Nat)(A:Fin (2^k)→S):
 centerEmbed h k (c•A)=c•centerEmbed h k A := by
 induction k with
 | zero => rfl
 | succ k ih =>
   apply split_inj k
   · change lower k (centerEmbed h (k+1) (c•A))=c • lower k (centerEmbed h (k+1) A)
     rw [emb_low,emb_low]
     change centerEmbed h k (c•lower k A)+h • centerEmbed h k (c•upper k A)=_
     rw [ih,ih]
     funext i; simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
   · change upper k (centerEmbed h (k+1) (c•A))=c • upper k (centerEmbed h (k+1) A)
     rw [emb_high,emb_high]
     change h • centerEmbed h k (c•upper k A)=_
     rw [ih]
     funext i; simp [Pi.smul_apply,smul_eq_mul]; ring
lemma dev_add (t:Nat→S)(k:Nat)(A B:Fin (2^k)→S):
 devAt t k (A+B)=devAt t k A+devAt t k B := by simp [devAt,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma dev_smul (t:Nat→S)(k:Nat)(c:S)(A:Fin (2^k)→S):
 devAt t k (c•A)=c*devAt t k A := by simp [devAt,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
def centerDev (T:Nat→S):(k:Nat)→(Fin (2^k)→S)→S
 | 0,V=>V ⟨0,by decide⟩
 | k+1,V=>centerDev T k (lower k V)+T k*centerDev T k (upper k V)
lemma dev_transport (h:S)(hh:2*h=1)(T:Nat→S)(k:Nat)(V:Fin (2^k)→S):
  devAt (fun j=>2*T j-1) k (centerEmbed h k V)=centerDev T k V := by
  induction k with
  | zero => simp [devAt,centerDev,centerEmbed,maskPrefix,Fin.sum_univ_one]
  | succ k ih =>
    rw [dev_split_source,emb_low,emb_high,dev_add,dev_smul,ih,ih,centerDev]
    linear_combination (T k*centerDev T k (upper k V))*hh
#print axioms centerEmbed
#print axioms emb_add
#print axioms emb_smul
#print axioms dev_transport
end D6Tag1DnormActual

namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
lemma err_addL (t δ n:Nat→S)(k:Nat)(A B C:Fin (2^k)→S):
  errBilinear t δ n k (A+B) C=errBilinear t δ n k A C+errBilinear t δ n k B C := by
  simp [errBilinear,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma err_addR (t δ n:Nat→S)(k:Nat)(A B C:Fin (2^k)→S):
  errBilinear t δ n k A (B+C)=errBilinear t δ n k A B+errBilinear t δ n k A C := by
  simp [errBilinear,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
lemma err_smulL (t δ n:Nat→S)(k:Nat)(c:S)(A B:Fin (2^k)→S):
  errBilinear t δ n k (c•A) B=c*errBilinear t δ n k A B := by
  simp [errBilinear,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
lemma err_smulR (t δ n:Nat→S)(k:Nat)(c:S)(A B:Fin (2^k)→S):
  errBilinear t δ n k A (c•B)=c*errBilinear t δ n k A B := by
  unfold errBilinear; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
lemma err_symm (t δ n:Nat→S)(k:Nat)(A B:Fin (2^k)→S):
  errBilinear t δ n k A B=errBilinear t δ n k B A := by
  unfold errBilinear; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [Nat.and_comm j.val i.val,Nat.xor_comm j.val i.val,mul_comm (A j) (B i)]
def centerErr (T σ N:Nat→S):(k:Nat)→(Fin (2^k)→S)→(Fin (2^k)→S)→S
 | 0,_,_=>0
 | k+1,A,B=>centerErr T σ N k (lower k A) (lower k B)+
   T k*(centerErr T σ N k (lower k A) (upper k B)+centerErr T σ N k (upper k A) (lower k B)+centerErr T σ N k (upper k A) (upper k B))+
   σ k*centerErr T σ N k (upper k A) (upper k B)+N k*centerDev T k (upper k A)*centerDev T k (upper k B)
lemma err_transport (h:S)(hh:2*h=1)(T σ N:Nat→S)(k:Nat)(A B:Fin (2^k)→S):
  errBilinear (fun j=>2*T j-1) (fun j=>4*σ j+1) (fun j=>4*N j) k (centerEmbed h k A) (centerEmbed h k B)=centerErr T σ N k A B := by
  have hsq:4*h^2=1:=by calc _=(2*h)^2:=by ring
                            _=1:=by rw [hh]; simp
  induction k with
  | zero=>simp [errBilinear,centerErr,centerEmbed,maskErr]
  | succ k ih=>
    rw [err_bsplit,emb_low,emb_low,emb_high,emb_high]
    simp_rw [err_addL,err_addR,err_smulL,err_smulR,ih,dev_smul,dev_transport h hh,centerErr]
    linear_combination (T k*(centerErr T σ N k (lower k A) (upper k B)+centerErr T σ N k (upper k A) (lower k B)))*hh+
      ((T k+σ k)*centerErr T σ N k (upper k A) (upper k B)+N k*centerDev T k (upper k A)*centerDev T k (upper k B))*hsq
#print axioms err_symm
#print axioms err_transport
end D6Tag1DnormActual

namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
lemma mulAt_addL (d:Nat→S)(k:Nat)(A B C:Fin (2^k)→S):
 mulAt d k (A+B) C=mulAt d k A C+mulAt d k B C := by funext m; simp [mulAt,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma mulAt_addR (d:Nat→S)(k:Nat)(A B C:Fin (2^k)→S):
 mulAt d k A (B+C)=mulAt d k A B+mulAt d k A C := by funext m; simp [mulAt,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
lemma mulAt_smulL (d:Nat→S)(k:Nat)(c:S)(A B:Fin (2^k)→S):
 mulAt d k (c•A) B=c•mulAt d k A B := by funext m; simp [mulAt,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
lemma mulAt_smulR (d:Nat→S)(k:Nat)(c:S)(A B:Fin (2^k)→S):
 mulAt d k A (c•B)=c•mulAt d k A B := by
  funext m; simp only [mulAt,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
lemma mulAt_symm (d:Nat→S)(k:Nat)(A B:Fin (2^k)→S):
 mulAt d k A B=mulAt d k B A := by
  funext m; unfold mulAt; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold mulK xorMask
  simp only [Nat.xor_comm j.val i.val,Nat.and_comm j.val i.val,mul_comm (A j) (B i)]
def centerMul (σ:Nat→S):(k:Nat)→(Fin (2^k)→S)→(Fin (2^k)→S)→(Fin (2^k)→S)
 | 0,A,B=>fun i=>A i*B i
 | k+1,A,B=>join k
    (centerMul σ k (lower k A) (lower k B)+σ k • centerMul σ k (upper k A) (upper k B))
    (centerMul σ k (lower k A) (upper k B)+centerMul σ k (upper k A) (lower k B)+centerMul σ k (upper k A) (upper k B))
lemma mul_transport (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(A B:Fin (2^k)→S):
  mulAt (fun j=>4*σ j+1) k (centerEmbed h k A) (centerEmbed h k B)=centerEmbed h k (centerMul σ k A B) := by
  have hsq:4*h^2=1:=by calc _=(2*h)^2:=by ring
                            _=1:=by rw [hh]; simp
  have h2:2*h^2=h:=by calc _=h*(2*h):=by ring
                          _=h:=by rw [hh,mul_one]
  induction k with
  | zero=>
    funext m
    have hm : m=0 := by apply Fin.ext; have hm:=m.isLt; norm_num at hm ⊢
    subst m
    simp [mulAt,mulK,centerEmbed,centerMul,xorMask,maskPrefix,Fin.sum_univ_one]
  | succ k ih=>
    apply split_inj k
    · rw [mul_lower,emb_low,emb_low,emb_high,emb_high,emb_low,centerMul,lower_join,upper_join]
      simp only [mulAt_addL,mulAt_addR,mulAt_smulL,mulAt_smulR,ih,emb_add,emb_smul]
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination (σ k*centerEmbed h k (centerMul σ k (upper k A) (upper k B)) i)*hsq+
        centerEmbed h k (centerMul σ k (upper k A) (upper k B)) i*h2
    · rw [mul_upper,emb_low,emb_low,emb_high,emb_high,emb_high,centerMul,upper_join]
      simp only [mulAt_addL,mulAt_addR,mulAt_smulL,mulAt_smulR,ih,emb_add,emb_smul]
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination centerEmbed h k (centerMul σ k (upper k A) (upper k B)) i*h2
#print axioms mulAt_symm
#print axioms mul_transport
end D6Tag1DnormActual

namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
lemma emb_sub (h:S)(k:Nat)(A B:Fin (2^k)→S):
 centerEmbed h k (A-B)=centerEmbed h k A-centerEmbed h k B := by
  have he : A-B=A+(-1:S)•B := by funext i; simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
  rw [he,emb_add,emb_smul]
  funext i; simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
def centerW (σ:Nat→S)(k:Nat)(A B:Fin (2^k)→S):Fin (2^k)→S :=
 centerMul σ k A A+centerMul σ k A B-σ k • centerMul σ k B B
def centerH (T σ N:Nat→S)(k:Nat)(A B:Fin (2^k)→S)(H bar:S):S :=
 (centerDev T k A+(1-T k)*centerDev T k B)*H+
   bar*(centerErr T σ N k A A+centerErr T σ N k A B-σ k*centerErr T σ N k B B-N k*(centerDev T k B)^2)
lemma normW_transport (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(A B:Fin (2^k)→S):
  normW (fun j=>4*σ j+1) k (centerEmbed h k A+h•centerEmbed h k B) (h•centerEmbed h k B)=centerEmbed h k (centerW σ k A B) := by
  have hsq:4*h^2=1:=by calc _=(2*h)^2:=by ring
                            _=1:=by rw [hh]; simp
  funext i
  change (sqAt (fun j=>4*σ j+1) k (centerEmbed h k A+h•centerEmbed h k B)) i-(4*σ k+1)*(sqAt (fun j=>4*σ j+1) k (h•centerEmbed h k B)) i=_
  simp only [sq_is_mul,mulAt_addL,mulAt_addR,mulAt_smulL,mulAt_smulR]
  rw [mulAt_symm (fun j=>4*σ j+1) k (centerEmbed h k B) (centerEmbed h k A)]
  simp only [mul_transport h hh,centerW,emb_sub,emb_add,emb_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination centerEmbed h k (centerMul σ k A B) i*hh-σ k*centerEmbed h k (centerMul σ k B B) i*hsq
lemma normH_transport (h:S)(hh:2*h=1)(T σ N:Nat→S)(k:Nat)(A B:Fin (2^k)→S)(H bar:S):
  normNextH (fun j=>2*T j-1) (fun j=>4*σ j+1) (fun j=>4*N j) k
    (centerEmbed h k A+h•centerEmbed h k B) (h•centerEmbed h k B) H bar=centerH T σ N k A B H bar := by
  have hsq:4*h^2=1:=by calc _=(2*h)^2:=by ring
                            _=1:=by rw [hh]; simp
  unfold normNextH hnext extra centerH
  simp only [err_square,err_addL,err_addR,err_smulL,err_smulR,dev_add,dev_smul]
  rw [err_symm _ _ _ k (centerEmbed h k B) (centerEmbed h k A)]
  simp only [err_transport h hh,dev_transport h hh]
  linear_combination (bar*centerErr T σ N k A B-centerDev T k B*T k*H+centerDev T k B*H)*hh-
    (bar*(σ k*centerErr T σ N k B B+N k*(centerDev T k B)^2))*hsq
def centerNO (T σ N:Nat→S)(bar:S):(k:Nat)→(Fin (2^k)→S)→S→S×S
 | 0,V,H=>(V ⟨0,by decide⟩,H)
 | k+1,V,H=>centerNO T σ N bar k (centerW σ k (lower k V) (upper k V))
   (centerH T σ N k (lower k V) (upper k V) H bar)
lemma actualNO_center (h:S)(hh:2*h=1)(T σ N:Nat→S)(bar:S)(k:Nat)(V:Fin (2^k)→S)(H:S):
  actualDnormNO (fun j=>2*T j-1) (fun j=>4*σ j+1) (fun j=>4*N j) bar k (centerEmbed h k V) H =
    centerNO T σ N bar k V H := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    rw [actualDnormNO,emb_low,emb_high,normW_transport h hh,normH_transport h hh,centerNO,ih]
#print axioms normW_transport
#print axioms normH_transport
#print axioms actualNO_center
end D6Tag1DnormActual
