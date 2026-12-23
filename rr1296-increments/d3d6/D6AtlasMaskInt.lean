import D6ActualNewton81
import D6AtlasDyadic
import D6AtlasIntegralBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
namespace AtlasMaskTensor
variable {R:Type*} [CommRing R]
def B (h:R) (a k:Fin 2) : R := if a=0 then if k=0 then 1 else 0 else h
def O (d:R) (k l m:Fin 2) : R :=
  if k.val ^^^ l.val=m.val then if k=1 ∧ l=1 then d else 1 else 0
def C (s:R) (a b q:Fin 2) : R :=
  if a=1 ∧ b=1 then if q=0 then s else 1
  else if a.val ^^^ b.val=q.val then 1 else 0
lemma cell (s h:R) (hh:2*h=1) (a b m:Fin 2) :
    (∑ k:Fin 2,∑ l:Fin 2,B h a k*B h b l*O (4*s+1) k l m)=
       ∑ q:Fin 2,C s a b q*B h q m := by
  have hsq : 4*h^2=1 := by calc _=(2*h)^2 := by ring
                              _=1 := by rw [hh]; simp
  have h2 : 2*h^2=h := by calc _=h*(2*h) := by ring
                             _=h := by rw [hh,mul_one]
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    simp [Fin.sum_univ_succ,B,O,C] <;>
    try ring
  · linear_combination s*hsq+h2
  · linear_combination h2
section Tensor
variable {I:Type*} [Fintype I] [DecidableEq I]
abbrev Bits (I:Type*) := I→Fin 2
def multiB (h:R)(a k:Bits I):R := ∏ j,B h (a j) (k j)
def multiO (d:I→R)(k l m:Bits I):R := ∏ j,O (d j) (k j) (l j) (m j)
def multiC (s:I→R)(a b q:Bits I):R := ∏ j,C (s j) (a j) (b j) (q j)
lemma tensor (s:I→R)(h:R)(hh:2*h=1)(a b m:Bits I) :
  (∑ k:Bits I,∑ l:Bits I,multiB h a k*multiB h b l*multiO (fun j=>4*s j+1) k l m)
   =∑ q:Bits I,multiC s a b q*multiB h q m := by
  unfold multiB multiO multiC
  simp_rw [←Finset.prod_mul_distrib]
  calc
    _ = ∑ k:Bits I, ∏ j:I,∑ l:Fin 2, B h (a j) (k j) * B h (b j) l * O (4*s j+1) (k j) l (m j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.prod_sum]
    _ = ∏ j:I, ∑ k:Fin 2,∑ l:Fin 2,B h (a j) k*B h (b j) l*O (4*s j+1) k l (m j) := by
      rw [Fintype.prod_sum]
    _ = ∏ j:I, ∑ q:Fin 2,C (s j) (a j) (b j) q*B h q (m j) := by
      apply Finset.prod_congr rfl
      intro j _
      exact cell (s j) h hh (a j) (b j) (m j)
    _ = _ := by rw [Fintype.prod_sum]
end Tensor
#print axioms cell
#print axioms tensor
end AtlasMaskTensor
namespace AtlasMaskTensor
def bit (j:Fin 16)(i:Fin 4):Fin 2 := if j.val.testBit i.val then 1 else 0
lemma bit_bij : Function.Bijective bit := by decide
noncomputable def bitEquiv : Fin 16≃Bits (Fin 4):=Equiv.ofBijective bit bit_bij
lemma bit_subset (a k:Fin 16) : AtlasDyadic.subset k a=true ↔ ∀ i:Fin 4, bit k i=1→bit a i=1 := by revert a k; decide
lemma bit_count (a:Fin 16) : (Finset.univ.filter fun i:Fin 4=>bit a i=1).card=AtlasDyadic.bitCount a := by revert a; decide
lemma bit_xor (k l m:Fin 16) : k.val ^^^ l.val=m.val ↔ ∀ i:Fin 4,(bit k i).val ^^^ (bit l i).val=(bit m i).val := by revert k l m; decide
lemma bit_and (k l:Fin 16)(i:Fin 4) : (bit ⟨k.val &&& l.val,by have h : k.val &&& l.val ≤ k.val := Nat.and_le_left; omega⟩ i=1)↔bit k i=1∧bit l i=1 := by revert k l i; decide
lemma multiB_phys (a k:Fin 16) :
    multiB (1/2:ℚ) (bit a) (bit k)=if AtlasDyadic.subset k a then 1/(2:ℚ)^AtlasDyadic.bitCount a else 0 := by
  by_cases hs:AtlasDyadic.subset k a=true
  · rw [if_pos hs]
    have H := (bit_subset a k).mp hs
    have hc (i:Fin 4) : B (1/2:ℚ) (bit a i) (bit k i)=if bit a i=1 then 1/2 else 1 := by
      have h:=H i
      generalize bit a i=a' at *
      generalize bit k i=k' at *
      fin_cases a' <;> fin_cases k' <;> simp [B] at *
    unfold multiB
    simp_rw [hc,Finset.prod_ite]
    rw [Finset.prod_const,Finset.prod_const,bit_count]
    simp [div_pow]
  · have H:=not_forall.mp (mt (bit_subset a k).mpr hs)
    obtain ⟨i,hi⟩:=H
    have hz : B (1/2:ℚ) (bit a i) (bit k i)=0 := by
      have h:=hi
      generalize bit a i=a' at *
      generalize bit k i=k' at *
      fin_cases a' <;> fin_cases k' <;> simp [B] at *
    rw [if_neg hs]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
def andMask (k l:Fin 16):Fin 16 := ⟨k.val &&& l.val,by have h:k.val &&& l.val≤k.val:=Nat.and_le_left; omega⟩
lemma multiO_phys (d:Fin 4→ℚ)(k l m:Fin 16) :
  multiO d (bit k) (bit l) (bit m)= if k.val ^^^ l.val=m.val then
    ∏ i∈AtlasDyadic.bits (andMask k l),d i else 0 := by
  by_cases hs:k.val ^^^ l.val=m.val
  · rw [if_pos hs]
    have H := (bit_xor k l m).mp hs
    unfold multiO
    simp only [O,H,if_true]
    have he (i:Fin 4) : (bit k i=1∧bit l i=1) ↔ i∈AtlasDyadic.bits (andMask k l) := by
      rw [←bit_and]
      simp [AtlasDyadic.bits,andMask,bit]
    simp_rw [he]
    rw [Finset.prod_ite]
    simp
  · rw [if_neg hs]
    obtain ⟨i,hi⟩:=not_forall.mp (mt (bit_xor k l m).mpr hs)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [O,hi])
#print axioms multiO_phys
#print axioms bit_bij
#print axioms bit_and
#print axioms multiB_phys
end AtlasMaskTensor

namespace AtlasMaskTensor
def BN (a k:Fin 16):ℚ := multiB (1/2:ℚ) (bit a) (bit k)
def ON (d:Fin 4→ℚ)(k l m:Fin 16):ℚ := multiO d (bit k) (bit l) (bit m)
def CN (s:Fin 4→ℚ)(a b q:Fin 16):ℚ := multiC s (bit a) (bit b) (bit q)
lemma scalar16 (s:Fin 4→ℚ)(a b m:Fin 16) :
    (∑ k:Fin 16,∑ l:Fin 16,BN a k*BN b l*ON (fun j=>4*s j+1) k l m)=
    ∑ q:Fin 16,CN s a b q*BN q m := by
  have h := tensor s (1/2:ℚ) (by norm_num) (bit a) (bit b) (bit m)
  unfold BN ON CN
  calc
    _ = ∑ k:Bits (Fin 4),∑ l:Bits (Fin 4),multiB (1/2:ℚ) (bit a) k*multiB (1/2:ℚ) (bit b) l*multiO (fun j=>4*s j+1) k l (bit m) := by
      simp only [←Equiv.sum_comp bitEquiv]
      rfl
    _ = _ := by
      rw [h]
      rw [←Equiv.sum_comp bitEquiv]
      rfl
lemma rawDs_phys (raw:Fin 137→Int)(r:ℚ)(m:Fin 16) :
    AtlasRaw137.rawDs raw r m=∏ i∈AtlasDyadic.bits m,AtlasRaw137.rawDelta raw r i := by
  fin_cases m <;> simp [AtlasRaw137.rawDs,AtlasRaw137.products,AtlasDyadic.bits,Finset.prod_filter,List.ofFn_succ,Fin.prod_univ_succ,Nat.testBit] <;> ring
#print axioms scalar16
#print axioms rawDs_phys
end AtlasMaskTensor

namespace AtlasMaskTensor
open AtlasIntegralBasis
abbrev V := Fin 6→ℚ
abbrev Tape := Fin 16→V
def emb (x:Tape)(k:Fin 16):V := ∑ a,BN a k • old (x a)
def oldConv (d:Fin 4→ℚ)(x y:Tape)(m:Fin 16):V :=
  ∑ k:Fin 16,∑ l:Fin 16,ON d k l m • AtlasSix.mul (x k) (y l)
def centerConv (s:Fin 4→ℚ)(x y:Tape)(q:Fin 16):V :=
  ∑ a:Fin 16,∑ b:Fin 16,CN s a b q • newMul (x a) (y b)
lemma mul_sumR (x:V)(f:Fin 16→V) : AtlasSix.mul x (∑ j,f j)=∑ j,AtlasSix.mul x (f j) := by
  induction (Finset.univ:Finset (Fin 16)) using Finset.induction with
  | empty => simp; exact (AtlasSix.mat_commute _ _).trans (by funext i; fin_cases i <;> simp [AtlasSix.mul])
  | insert a s ha ih=>rw [Finset.sum_insert ha,Finset.sum_insert ha,AtlasSix.mul_add_right,ih]
lemma mul_sumL (f:Fin 16→V)(x:V) : AtlasSix.mul (∑ j,f j) x=∑ j,AtlasSix.mul (f j) x := by
  rw [AtlasSix.mat_commute,mul_sumR]
  apply Finset.sum_congr rfl
  intro j _
  exact AtlasSix.mat_commute _ _
lemma mul_smulL (r:ℚ)(x y:V) : AtlasSix.mul (r•x) y=r•AtlasSix.mul x y := by
  rw [AtlasSix.mat_commute,AtlasSix.mul_smul_right,AtlasSix.mat_commute y x]
lemma old_sum (f:Fin 16→V) : old (∑ j,f j)=∑ j,old (f j) := by
  exact map_sum AtlasDyadic.oldAdd f Finset.univ
lemma old_smul (r:ℚ)(x:V) : old (r•x)=r•old x := AtlasDyadic.old_scale r x
lemma swap4 (f:Fin 16→Fin 16→Fin 16→Fin 16→V) :
    (∑ k,∑ l,∑ a,∑ b,f k l a b)=∑ a,∑ b,∑ k,∑ l,f k l a b := by
  calc
    _=∑ k,∑ a,∑ l,∑ b,f k l a b := by
      apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_comm]
    _=∑ a,∑ k,∑ l,∑ b,f k l a b := by rw [Finset.sum_comm]
    _=∑ a,∑ k,∑ b,∑ l,f k l a b := by
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_comm]
    _=∑ a,∑ b,∑ k,∑ l,f k l a b := by
      apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
lemma conv_transport (s:Fin 4→ℚ)(x y:Tape)(m:Fin 16) :
    oldConv (fun j=>4*s j+1) (emb x) (emb y) m = emb (centerConv s x y) m := by
  let d:=fun j=>4*s j+1
  let w:=fun a b=>old (newMul (x a) (y b))
  have left : oldConv d (emb x) (emb y) m=∑ k,∑ l,∑ a,∑ b,(BN a k*BN b l*ON d k l m) • w a b := by
    unfold oldConv emb
    simp_rw [mul_sumL,mul_sumR,Finset.smul_sum,mul_smulL,AtlasSix.mul_smul_right,old_mul,smul_smul]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    congr 1
    ring
  have right : emb (centerConv s x y) m=∑ q,∑ a,∑ b,(CN s a b q*BN q m) • w a b := by
    unfold emb centerConv
    simp_rw [old_sum,old_smul,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    congr 1
    ring
  change oldConv d (emb x) (emb y) m=_
  rw [left,right,swap4]
  have hr : (∑ q,∑ a,∑ b,(CN s a b q*BN q m) • w a b)=∑ a,∑ b,∑ q,(CN s a b q*BN q m) • w a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
  rw [hr]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  simp_rw [←Finset.sum_smul]
  rw [scalar16]
#print axioms conv_transport
end AtlasMaskTensor

namespace AtlasMaskTensor
open AtlasIntegralBasis
abbrev TapeInt := Fin 16→Fin 6→Int
def castTape (v:TapeInt):Tape := fun j i=>(v j i:ℚ)
def embInt (v:TapeInt):Tape := emb (castTape v)
def centerConvInt (s:Fin 4→Int)(x y:TapeInt)(q:Fin 16):Fin 6→Int :=
  ∑ a:Fin 16,∑ b:Fin 16,multiC s (bit a) (bit b) (bit q) • newMul (x a) (y b)
lemma C_cast (s:Int)(a b q:Fin 2) : ((C (R:=Int) s a b q:Int):ℚ)=C (s:ℚ) a b q := by
  unfold C; split_ifs <;> simp
lemma CN_cast (s:Fin 4→Int)(a b q:Fin 16) :
    ((multiC (R:=Int) s (bit a) (bit b) (bit q):Int):ℚ)=CN (fun j=>(s j:ℚ)) a b q := by
  simp [multiC,CN,Int.cast_prod,C_cast]
lemma centerConv_cast (s:Fin 4→Int)(x y:TapeInt) :
    castTape (centerConvInt s x y)=centerConv (fun j=>(s j:ℚ)) (castTape x) (castTape y) := by
  funext q i
  unfold castTape centerConvInt centerConv
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,CN_cast]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [show ((newMul (R:=Int) (x a) (y b) i:Int):ℚ)=newMul (fun j=>(x a j:ℚ)) (fun j=>(y b j:ℚ)) i from congrFun (newMul_cast (x a) (y b)) i]
lemma emb_A_int (v:TapeInt) : embInt v=AtlasDyadic.readEmbeddedA v := by
  funext k i
  rw [AtlasDyadic.readEmbeddedA_exact]
  unfold embInt emb castTape BN
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,multiB_phys]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp [old,AtlasDyadic.oldInput,AtlasIntegralBasis.k2,AtlasDyadic.k2] <;> fin_cases i <;> simp <;> ring
lemma dmul_phys (raw:Fin 137→Int)(r:ℚ)(x y:Tape):
  AtlasXorPower.dmul AtlasSix.mul (AtlasRaw137.srcDs raw r) x y=oldConv (AtlasRaw137.rawDelta raw r) x y := by
  funext m i
  unfold AtlasXorPower.dmul oldConv ON
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,multiO_phys]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  by_cases h:k.val ^^^ l.val=m.val
  · simp [h,AtlasRaw137.srcDs,show k.val &&& l.val<16 by have hh:k.val &&& l.val≤k.val:=Nat.and_le_left; omega,rawDs_phys,andMask]
  · simp [h]
lemma dmul_embInt (raw:Fin 137→Int)(r:ℚ)(s:Fin 4→Int)(h:∀ j,AtlasRaw137.rawDelta raw r j=4*(s j:ℚ)+1)(x y:TapeInt):
  AtlasXorPower.dmul AtlasSix.mul (AtlasRaw137.srcDs raw r) (embInt x) (embInt y)=embInt (centerConvInt s x y) := by
  rw [dmul_phys,show AtlasRaw137.rawDelta raw r=fun j=>4*(s j:ℚ)+1 by funext j; exact h j]
  unfold embInt
  rw [centerConv_cast]
  funext m
  exact conv_transport _ _ _ _
#print axioms centerConv_cast
#print axioms emb_A_int
#print axioms dmul_phys
#print axioms dmul_embInt
end AtlasMaskTensor
