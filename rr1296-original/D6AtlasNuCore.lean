import D6AtlasSixBridge
import D6AtlasStartupInt
import Mathlib.Algebra.Ring.Subring.Basic
import D6AtlasCenterNO
import D6AtlasMaskInt
namespace AtlasSixBridge
open AtlasIntegralBasis D6ActualJbase
abbrev W := WorkSix ℚ
def castVec (v:Fin 6→Int):Fin 6→ℚ:=fun i=>(v i:ℚ)
noncomputable def intEnc (v:Fin 6→Int):W := enc (old (castVec v))
lemma intEnc_zero : intEnc 0=0 := by
  unfold intEnc
  change enc (AtlasDyadic.oldAdd (0:Fin 6→ℚ))=0
  rw [map_zero,enc_zero]
lemma intEnc_add (x y:Fin 6→Int):intEnc (x+y)=intEnc x+intEnc y := by
  have h:castVec (x+y)=castVec x+castVec y := by funext i; simp [castVec,Pi.add_apply]
  unfold intEnc; rw [h]
  change enc (AtlasDyadic.oldAdd (castVec x+castVec y))=_
  rw [map_add,enc_add]
  rfl
lemma intEnc_neg (x:Fin 6→Int):intEnc (-x)=-intEnc x := by
  have h:castVec (-x)=-castVec x := by funext i; simp [castVec,Pi.neg_apply]
  unfold intEnc; rw [h]
  change encAdd (AtlasDyadic.oldAdd (-castVec x))=_
  rw [map_neg,map_neg]
  rfl
lemma intEnc_mul (x y:Fin 6→Int):intEnc (newMul x y)=intEnc x*intEnc y := by
  unfold intEnc
  unfold castVec
  rw [←enc_mul,lattice_closed]
lemma castOne : castVec (AtlasSix.one6:Fin 6→Int)=(AtlasSix.one6:Fin 6→ℚ) := by
  funext i; fin_cases i <;> simp [castVec,AtlasSix.one6]
lemma oldOne : old (AtlasSix.one6:Fin 6→ℚ)=AtlasSix.one6 := by
  funext i; fin_cases i <;> simp [old,k2,AtlasSix.one6]
lemma intEnc_one : intEnc (AtlasSix.one6:Fin 6→Int)=1 := by rw [intEnc,castOne,oldOne,enc_one]
noncomputable def intOrder : Subring W where
  carrier:=Set.range intEnc
  zero_mem':=⟨0,intEnc_zero⟩
  one_mem':=⟨AtlasSix.one6,intEnc_one⟩
  add_mem':=by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,intEnc_add x y⟩
  mul_mem':=by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨newMul x y,intEnc_mul x y⟩
  neg_mem':=by rintro _ ⟨x,rfl⟩; exact ⟨-x,intEnc_neg x⟩
lemma intEnc_scalar (a:Int):intEnc (a•(AtlasSix.one6:Fin 6→Int))=scalar (a:ℚ) := by
  unfold intEnc scalar
  have h:castVec (a•(AtlasSix.one6:Fin 6→Int))=(a:ℚ)•castVec AtlasSix.one6 := by
    funext i; simp [castVec,Pi.smul_apply,smul_eq_mul,Int.cast_mul]
  rw [h,castOne]
  have he : old ((a:ℚ) • (AtlasSix.one6:Fin 6→ℚ))=(a:ℚ) • old AtlasSix.one6 := AtlasDyadic.old_scale _ _
  rw [he,oldOne]
lemma scalar_mem (a:Int):scalar (a:ℚ)∈intOrder := ⟨a•AtlasSix.one6,intEnc_scalar a⟩
#print axioms intOrder
#print axioms scalar_mem
end AtlasSixBridge
namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
def allMem (P:Subring S)(k:Nat)(A:Fin (2^k)→S):Prop := ∀ i,A i∈P
lemma low_mem (P:Subring S)(k:Nat)(A:Fin (2^(k+1))→S)(h:allMem P _ A):allMem P k (lower k A) := fun i=>h _
lemma high_mem (P:Subring S)(k:Nat)(A:Fin (2^(k+1))→S)(h:allMem P _ A):allMem P k (upper k A) := fun i=>h _
lemma join_mem (P:Subring S)(k:Nat)(A B:Fin (2^k)→S)(ha:allMem P k A)(hb:allMem P k B):allMem P (k+1) (join k A B) := by
  intro i; unfold join; split_ifs <;> first | exact ha _ | exact hb _
lemma centerDev_mem (P:Subring S)(T:Nat→S)(ht:∀ j,T j∈P)(k:Nat)(A:Fin (2^k)→S)(ha:allMem P k A):
  centerDev T k A∈P := by
  induction k with
  | zero=>exact ha _
  | succ k ih=>
    rw [centerDev]
    exact P.add_mem (ih _ (low_mem P k A ha)) (P.mul_mem (ht k) (ih _ (high_mem P k A ha)))
lemma centerMul_mem (P:Subring S)(σ:Nat→S)(hs:∀ j,σ j∈P)(k:Nat)(A B:Fin (2^k)→S)(ha:allMem P k A)(hb:allMem P k B):
  allMem P k (centerMul σ k A B) := by
  induction k with
  | zero=>intro i; exact P.mul_mem (ha i) (hb i)
  | succ k ih=>
    rw [centerMul]; apply join_mem
    · intro i
      exact P.add_mem (ih _ _ (low_mem P k A ha) (low_mem P k B hb) i)
        (P.mul_mem (hs k) (ih _ _ (high_mem P k A ha) (high_mem P k B hb) i))
    · intro i
      exact P.add_mem
        (P.add_mem (ih _ _ (low_mem P k A ha) (high_mem P k B hb) i)
          (ih _ _ (high_mem P k A ha) (low_mem P k B hb) i))
        (ih _ _ (high_mem P k A ha) (high_mem P k B hb) i)
lemma centerErr_mem (P:Subring S)(T σ N:Nat→S)(ht:∀ j,T j∈P)(hs:∀ j,σ j∈P)(hn:∀ j,N j∈P)
  (k:Nat)(A B:Fin (2^k)→S)(ha:allMem P k A)(hb:allMem P k B):
  centerErr T σ N k A B∈P := by
  induction k with
  | zero=>exact P.zero_mem
  | succ k ih=>
    rw [centerErr]
    have haL:=low_mem P k A ha
    have haH:=high_mem P k A ha
    have hbL:=low_mem P k B hb
    have hbH:=high_mem P k B hb
    exact P.add_mem
      (P.add_mem (P.add_mem (ih _ _ haL hbL) (P.mul_mem (ht k) (P.add_mem (P.add_mem (ih _ _ haL hbH) (ih _ _ haH hbL)) (ih _ _ haH hbH))))
        (P.mul_mem (hs k) (ih _ _ haH hbH)))
      (P.mul_mem (P.mul_mem (hn k) (centerDev_mem P T ht k _ haH)) (centerDev_mem P T ht k _ hbH))
lemma centerW_mem (P:Subring S)(σ:Nat→S)(hs:∀ j,σ j∈P)(k:Nat)(A B:Fin (2^k)→S)(ha:allMem P k A)(hb:allMem P k B):
  allMem P k (centerW σ k A B) := by
  intro i; exact P.sub_mem (P.add_mem (centerMul_mem P σ hs k A A ha ha i) (centerMul_mem P σ hs k A B ha hb i))
    (P.mul_mem (hs k) (centerMul_mem P σ hs k B B hb hb i))
lemma centerH_mem (P:Subring S)(T σ N:Nat→S)(ht:∀ j,T j∈P)(hs:∀ j,σ j∈P)(hn:∀ j,N j∈P)
  (k:Nat)(A B:Fin (2^k)→S)(ha:allMem P k A)(hb:allMem P k B)(H bar:S)(hH:H∈P)(hbar:bar∈P):
  centerH T σ N k A B H bar∈P := by
  unfold centerH
  have da:=centerDev_mem P T ht k A ha
  have db:=centerDev_mem P T ht k B hb
  have eaa:=centerErr_mem P T σ N ht hs hn k A A ha ha
  have eab:=centerErr_mem P T σ N ht hs hn k A B ha hb
  have ebb:=centerErr_mem P T σ N ht hs hn k B B hb hb
  exact P.add_mem
    (P.mul_mem (P.add_mem da (P.mul_mem (P.sub_mem P.one_mem (ht k)) db)) hH)
    (P.mul_mem hbar
      (P.sub_mem (P.sub_mem (P.add_mem eaa eab) (P.mul_mem (hs k) ebb))
        (P.mul_mem (hn k) (P.pow_mem db 2))))
lemma centerNO_mem (P:Subring S)(T σ N:Nat→S)(ht:∀ j,T j∈P)(hs:∀ j,σ j∈P)(hn:∀ j,N j∈P)
  (bar:S)(hbar:bar∈P)(k:Nat)(V:Fin (2^k)→S)(hv:allMem P k V)(H:S)(hH:H∈P):
  (centerNO T σ N bar k V H).1∈P ∧ (centerNO T σ N bar k V H).2∈P := by
  induction k generalizing H with
  | zero=>exact ⟨hv _,hH⟩
  | succ k ih=>
    rw [centerNO]
    exact ih _ (centerW_mem P σ hs k _ _ (low_mem P k V hv) (high_mem P k V hv)) _
      (centerH_mem P T σ N ht hs hn k _ _ (low_mem P k V hv) (high_mem P k V hv) _ _ hH hbar)
#print axioms centerNO_mem
end D6Tag1DnormActual
namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
lemma centerDev_congr (T T':Nat→S)(k:Nat)(ht:∀ j<k,T j=T' j)(V:Fin (2^k)→S):
 centerDev T k V=centerDev T' k V := by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [centerDev,centerDev,ht k (Nat.lt_succ_self k)]
   have h:∀ j<k,T j=T' j:=fun j hj=>ht j (Nat.lt_trans hj (Nat.lt_succ_self k))
   rw [ih h,ih h]
lemma centerMul_congr (σ σ':Nat→S)(k:Nat)(hs:∀ j<k,σ j=σ' j)(A B:Fin (2^k)→S):
 centerMul σ k A B=centerMul σ' k A B := by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [centerMul,centerMul,hs k (Nat.lt_succ_self k)]
   have h:∀ j<k,σ j=σ' j:=fun j hj=>hs j (Nat.lt_trans hj (Nat.lt_succ_self k))
   simp_rw [ih h]
lemma centerErr_congr (T σ N T' σ' N':Nat→S)(k:Nat)(ht:∀ j<k,T j=T' j)(hs:∀ j<k,σ j=σ' j)(hn:∀ j<k,N j=N' j)
 (A B:Fin (2^k)→S):centerErr T σ N k A B=centerErr T' σ' N' k A B := by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [centerErr,centerErr,ht k (Nat.lt_succ_self k),hs k (Nat.lt_succ_self k),hn k (Nat.lt_succ_self k)]
   have hT:∀ j<k,T j=T' j:=fun j hj=>ht j (Nat.lt_trans hj (Nat.lt_succ_self k))
   have hS:∀ j<k,σ j=σ' j:=fun j hj=>hs j (Nat.lt_trans hj (Nat.lt_succ_self k))
   have hN:∀ j<k,N j=N' j:=fun j hj=>hn j (Nat.lt_trans hj (Nat.lt_succ_self k))
   simp_rw [ih hT hS hN,centerDev_congr T T' k hT]
lemma centerNO_congr (T σ N T' σ' N':Nat→S)(bar:S)(k:Nat)(ht:∀ j<k,T j=T' j)(hs:∀ j<k,σ j=σ' j)(hn:∀ j<k,N j=N' j)(V:Fin (2^k)→S)(H:S):
 centerNO T σ N bar k V H=centerNO T' σ' N' bar k V H := by
 induction k generalizing H with
 | zero=>rfl
 | succ k ih=>
   rw [centerNO,centerNO]
   have hT:∀ j<k,T j=T' j:=fun j hj=>ht j (Nat.lt_trans hj (Nat.lt_succ_self k))
   have hS:∀ j<k,σ j=σ' j:=fun j hj=>hs j (Nat.lt_trans hj (Nat.lt_succ_self k))
   have hN:∀ j<k,N j=N' j:=fun j hj=>hn j (Nat.lt_trans hj (Nat.lt_succ_self k))
   rw [ih hT hS hN]
   unfold centerW centerH
   simp_rw [centerMul_congr σ σ' k hS,centerDev_congr T T' k hT,centerErr_congr T σ N T' σ' N' k hT hS hN]
   rw [ht k (Nat.lt_succ_self k),hs k (Nat.lt_succ_self k),hn k (Nat.lt_succ_self k)]
lemma centerNO_mem_lt (P:Subring S)(T σ N:Nat→S)(bar:S)(hbar:bar∈P)(k:Nat)
 (ht:∀ j<k,T j∈P)(hs:∀ j<k,σ j∈P)(hn:∀ j<k,N j∈P)(V:Fin (2^k)→S)(hv:allMem P k V)(H:S)(hH:H∈P):
  (centerNO T σ N bar k V H).1∈P ∧ (centerNO T σ N bar k V H).2∈P := by
  let T':Nat→S:=fun j=>if j<k then T j else 0
  let σ':Nat→S:=fun j=>if j<k then σ j else 0
  let N':Nat→S:=fun j=>if j<k then N j else 0
  have hT:∀ j,T' j∈P:=by intro j; unfold T'; split_ifs with h; exact ht j h; exact P.zero_mem
  have hS:∀ j,σ' j∈P:=by intro j; unfold σ'; split_ifs with h; exact hs j h; exact P.zero_mem
  have hN:∀ j,N' j∈P:=by intro j; unfold N'; split_ifs with h; exact hn j h; exact P.zero_mem
  have he:= centerNO_congr T σ N T' σ' N' bar k (fun j hj=>by simp [T',hj]) (fun j hj=>by simp [σ',hj]) (fun j hj=>by simp [N',hj]) V H
  rw [he]
  exact centerNO_mem P T' σ' N' hT hS hN bar hbar k V hv H hH
#print axioms centerNO_congr
#print axioms centerNO_mem_lt
end D6Tag1DnormActual

namespace D6Tag1DnormActual
variable {R S:Type*} [CommRing R] [CommRing S]
lemma centerEmb_map (f:R→+*S)(h:R)(k:Nat)(A:Fin (2^k)→R):
   f∘centerEmbed h k A=centerEmbed (f h) k (f∘A) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    apply split_inj k
    · change f∘lower k (centerEmbed h (k+1) A)=lower k (centerEmbed (f h) (k+1) (f∘A))
      rw [emb_low,emb_low]
      have hL:=ih (lower k A); have hU:=ih (upper k A)
      funext i
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
      rw [show f (centerEmbed h k (lower k A) i)=centerEmbed (f h) k (f∘lower k A) i from congrFun hL i,
        show f (centerEmbed h k (upper k A) i)=centerEmbed (f h) k (f∘upper k A) i from congrFun hU i]
      rfl
    · change f∘upper k (centerEmbed h (k+1) A)=upper k (centerEmbed (f h) (k+1) (f∘A))
      rw [emb_high,emb_high]
      have hU:=ih (upper k A)
      funext i
      simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
      rw [show f (centerEmbed h k (upper k A) i)=centerEmbed (f h) k (f∘upper k A) i from congrFun hU i]
      rfl
lemma emb_zero' (h:S)(k:Nat):centerEmbed h k (0:Fin (2^k)→S)=0 := by
  have h0:=emb_add h k (0:Fin (2^k)→S) 0
  simpa using h0
def centerAddHom (h:S)(k:Nat):(Fin (2^k)→S)→+ (Fin (2^k)→S) where
  toFun:=centerEmbed h k
  map_zero':=emb_zero' h k
  map_add':=emb_add h k
def single16 (S:Type*) [CommRing S](j:Fin 16):Fin 16→S := fun i=>if i=j then 1 else 0
lemma center_single16 (j m:Fin 16):
    centerEmbed (1/2:ℚ) 4 (single16 ℚ j) m=AtlasMaskTensor.BN j m := by
  revert j m; decide +kernel
lemma center_array16 (f:ℚ→+*S)(V:Fin 16→S)(m:Fin 16):
    centerEmbed (f (1/2)) 4 V m=∑ j:Fin 16,f (AtlasMaskTensor.BN j m)*V j := by
  have hv : V=∑ j:Fin 16,V j • single16 S j := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,single16,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  calc
    _=centerAddHom (f (1/2)) 4 (∑ j:Fin 16,V j•single16 S j) m := by
      change centerEmbed (f (1/2)) 4 V m=centerEmbed (f (1/2)) 4 _ m
      exact congrArg (fun Q=>centerEmbed (f (1/2)) 4 Q m) hv
    _=∑ j:Fin 16,V j*centerEmbed (f (1/2)) 4 (single16 S j) m := by
      rw [map_sum]
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl; intro j _
      change centerEmbed (f (1/2)) 4 (V j•single16 S j) m=_
      rw [emb_smul]; rfl
    _=_ := by
      apply Finset.sum_congr rfl; intro j _
      have hmap:=centerEmb_map f (1/2:ℚ) 4 (single16 ℚ j)
      have hsingle : f∘single16 ℚ j=single16 S j := by funext i; simp [single16]
      rw [hsingle] at hmap
      rw [←congrFun hmap m,Function.comp_apply,center_single16,mul_comm]
#print axioms center_single16
#print axioms center_array16
end D6Tag1DnormActual
namespace AtlasSixBridge
open AtlasEmbed AtlasMaskTensor AtlasRaw137 AtlasIntegralBasis D6Tag1DnormActual D6ActualJbase
lemma encodeU_center (v:Fin 137→Int)(i:Fin 16):
    enc ((exactStart (embed v)).U i)=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (UInteger v j)) i := by
  rw [U_exact]
  change enc (embInt (UInteger v) i)=centerEmbed (scalarHom (1/2:ℚ)) 4 (fun j=>intEnc (UInteger v j)) i
  rw [center_array16 scalarHom]
  unfold embInt emb
  rw [enc_sum]
  simp only [enc_smul]
  rfl
noncomputable def physT (v:Fin 137→Int)(i:Nat):W := scalar ((rawT (embed v) i+1)/2)
noncomputable def physN (v:Fin 137→Int)(i:Nat):W := scalar (rawN (embed v) i/4)
noncomputable def physSigma (v:Fin 137→Int)(i:Nat):W :=
   scalar (((rawT (embed v) i)^2+(exactStart (embed v)).r*rawN (embed v) i-1)/4)
lemma physT_eq (v:Fin 137→Int): (normInputs (embed v)).1=fun i=>2*physT v i-1 := by
  funext i
  change scalarHom (rawT (embed v) i)=2*scalarHom ((rawT (embed v) i+1)/2)-1
  have h: scalarHom (2*((rawT (embed v) i+1)/2)-1)=2*scalarHom ((rawT (embed v) i+1)/2)-1 := by
    have h2 : scalarHom (2:ℚ)= (2:W) := map_natCast _ 2
    have h4 : scalarHom (4:ℚ)= (4:W) := map_natCast _ 4
    simp [h2,h4]
  rw [←h]
  congr 1
  ring
lemma physN_eq (v:Fin 137→Int): (normInputs (embed v)).2.2=fun i=>4*physN v i := by
  funext i
  change scalarHom (rawN (embed v) i)=4*scalarHom (rawN (embed v) i/4)
  have h: scalarHom (4*(rawN (embed v) i/4))=4*scalarHom (rawN (embed v) i/4) := by
    have h2 : scalarHom (2:ℚ)= (2:W) := map_natCast _ 2
    have h4 : scalarHom (4:ℚ)= (4:W) := map_natCast _ 4
    simp [h2,h4]
  rw [←h]
  congr 1
  ring
lemma physSigma_eq (v:Fin 137→Int): (normInputs (embed v)).2.1=fun i=>4*physSigma v i+1 := by
  funext i
  let q:= (rawT (embed v) i)^2+(exactStart (embed v)).r*rawN (embed v) i
  change scalarHom q=4*scalarHom ((q-1)/4)+1
  have h:scalarHom (4*((q-1)/4)+1)=4*scalarHom ((q-1)/4)+1 := by
    have h2 : scalarHom (2:ℚ)= (2:W) := map_natCast _ 2
    have h4 : scalarHom (4:ℚ)= (4:W) := map_natCast _ 4
    simp [h2,h4]
  rw [←h]
  congr 1
  ring
lemma physT_mem (v:Fin 137→Int)(i:Nat)(hi:i<4):physT v i∈intOrder := by
  have h:physT v i=scalar (tInput v ⟨i,hi⟩:ℚ) := by
    unfold physT rawT
    simp only [hi,↓reduceDIte,embed_block,blockInt,tInput,if_true,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    congr 1; ring
  rw [h]; exact scalar_mem _
lemma physN_mem (v:Fin 137→Int)(i:Nat)(hi:i<4):physN v i∈intOrder := by
  have h:physN v i=scalar (v (blockIdx ⟨i,hi⟩ 1):ℚ) := by
    unfold physN rawN
    simp [hi,embed_block,blockInt]
  rw [h]; exact scalar_mem _
lemma physSigma_mem (v:Fin 137→Int)(i:Nat)(hi:i<4):physSigma v i∈intOrder := by
  have h:physSigma v i=scalar (sigmaInt v ⟨i,hi⟩:ℚ) := by
    unfold physSigma rawT rawN
    simp only [hi,↓reduceDIte,r_exact]
    change scalar ((rawDelta (embed v) (rInt v:ℚ) ⟨i,hi⟩-1)/4)=_
    rw [sigma_exact]
    congr 1; ring
  rw [h]; exact scalar_mem _
lemma actualNO_int (v:Fin 137→Int):
    (actualNO (embed v)).1∈intOrder ∧ (actualNO (embed v)).2∈intOrder := by
  have hb : enc (AtlasSix.barOf (exactStart (embed v)).x)=intEnc (barInt v) := by
    change enc (AtlasSix.barOf (readX (embed v)))=_
    rw [bar_exact]; rfl
  have hH : enc (exactStart (embed v)).H0=intEnc (HInteger v) := by rw [H_exact]; rfl
  have hh : 2*(scalar (1/2:ℚ):W)=1 := by
    change 2*scalarHom (1/2:ℚ)=1
    have h : scalarHom (2*(1/2):ℚ)=2*scalarHom (1/2:ℚ) := by
      have h2 : scalarHom (2:ℚ)= (2:W) := map_natCast _ 2
      rw [map_mul,h2]
    rw [←h,show (2*(1/2):ℚ)=1 by norm_num,map_one]
  change (actualDnormNO (normInputs (embed v)).1 (normInputs (embed v)).2.1 (normInputs (embed v)).2.2 (enc (AtlasSix.barOf (exactStart (embed v)).x)) 4 (fun i=>enc ((exactStart (embed v)).U i)) (enc (exactStart (embed v)).H0)).1∈intOrder ∧
    (actualDnormNO (normInputs (embed v)).1 (normInputs (embed v)).2.1 (normInputs (embed v)).2.2 (enc (AtlasSix.barOf (exactStart (embed v)).x)) 4 (fun i=>enc ((exactStart (embed v)).U i)) (enc (exactStart (embed v)).H0)).2∈intOrder
  rw [physT_eq,physN_eq,physSigma_eq,hb,hH]
  simp_rw [encodeU_center]
  rw [actualNO_center (scalar (1/2:ℚ)) hh]
  exact centerNO_mem_lt intOrder (physT v) (physSigma v) (physN v)
    (intEnc (barInt v)) ⟨_,rfl⟩ 4 (physT_mem v) (physSigma_mem v) (physN_mem v)
    (fun j=>intEnc (UInteger v j)) (fun j=>⟨_,rfl⟩)
    (intEnc (HInteger v)) ⟨_,rfl⟩
lemma actualN_int (v:Fin 137→Int):∃ z:Fin 6→Int, actualN (embed v)=old (castVec z) := by
  obtain ⟨z,hz⟩:=(actualNO_int v).1
  refine ⟨z,?_⟩
  apply enc_inj
  rw [actualN,enc_decode,←hz]
  rfl
lemma actualOut_int (v:Fin 137→Int):∃ z:Fin 6→Int, actualOut (embed v)=old (castVec z) := by
  obtain ⟨z,hz⟩:=(actualNO_int v).2
  refine ⟨z,?_⟩
  apply enc_inj
  rw [actualOut,enc_decode,←hz]
  rfl
#print axioms encodeU_center
#print axioms actualNO_int
#print axioms actualN_int
#print axioms actualOut_int
end AtlasSixBridge

namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
def actualL (d:Nat→S):(k:Nat)→(Fin (2^k)→S)→(Fin (2^k)→S)
 | 0,_=>fun _=>1
 | k+1,V=>
   let A:=lower k V
   let B:=upper k V
   let L:=actualL d k (normW d k A B)
   join k (mulAt d k A L) ((-1:S) • mulAt d k B L)
def centerL (σ:Nat→S):(k:Nat)→(Fin (2^k)→S)→(Fin (2^k)→S)
 | 0,_=>fun _=>1
 | k+1,V=>
   let A:=lower k V
   let B:=upper k V
   let L:=centerL σ k (centerW σ k A B)
   join k (centerMul σ k (A+B) L) ((-1:S) • centerMul σ k B L)
lemma actualL_center (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(V:Fin (2^k)→S):
  actualL (fun j=>4*σ j+1) k (centerEmbed h k V)=centerEmbed h k (centerL σ k V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [actualL,emb_low,emb_high,normW_transport h hh,ih,centerL]
    apply split_inj k
    · rw [lower_join,emb_low,lower_join,upper_join]
      simp only [mulAt_addL,mulAt_smulL,mul_transport h hh,emb_add,emb_smul]
      have H : centerEmbed h k (centerMul σ k (lower k V+upper k V) (centerL σ k (centerW σ k (lower k V) (upper k V))))=
        centerEmbed h k (centerMul σ k (lower k V) (centerL σ k (centerW σ k (lower k V) (upper k V))))+
        centerEmbed h k (centerMul σ k (upper k V) (centerL σ k (centerW σ k (lower k V) (upper k V)))) := by
        have H0:=mul_transport h hh σ k (lower k V+upper k V) (centerL σ k (centerW σ k (lower k V) (upper k V)))
        rw [emb_add,mulAt_addL,mul_transport h hh,mul_transport h hh] at H0
        exact H0.symm
      rw [H]
      funext i; simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination centerEmbed h k (centerMul σ k (upper k V) (centerL σ k (centerW σ k (lower k V) (upper k V)))) i * hh
    · rw [upper_join,emb_high,upper_join]
      simp only [mulAt_smulL,mul_transport h hh,emb_smul]
      funext i; simp [Pi.smul_apply,smul_eq_mul]
#print axioms actualL_center
end D6Tag1DnormActual

namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
lemma centerL_congr (σ σ':Nat→S)(k:Nat)(hs:∀ j<k,σ j=σ' j)(V:Fin (2^k)→S) :
 centerL σ k V=centerL σ' k V := by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [centerL,centerL]
   have h:∀ j<k,σ j=σ' j:=fun j hj=>hs j (Nat.lt_trans hj (Nat.lt_succ_self k))
   simp_rw [ih h,centerMul_congr σ σ' k h]
   unfold centerW
   simp_rw [centerMul_congr σ σ' k h,hs k (Nat.lt_succ_self k)]
lemma centerL_mem (P:Subring S)(σ:Nat→S)(hs:∀ j,σ j∈P)(k:Nat)(V:Fin (2^k)→S)(hv:allMem P k V) :
 allMem P k (centerL σ k V) := by
 induction k with
 | zero=>intro i; exact P.one_mem
 | succ k ih=>
   rw [centerL]
   have ha:=low_mem P k V hv
   have hb:=high_mem P k V hv
   have hl:=ih _ (centerW_mem P σ hs k _ _ ha hb)
   apply join_mem
   · exact centerMul_mem P σ hs k _ _ (fun i=>P.add_mem (ha i) (hb i)) hl
   · intro i
     exact P.mul_mem (P.neg_mem P.one_mem) (centerMul_mem P σ hs k _ _ hb hl i)
lemma centerL_mem_lt (P:Subring S)(σ:Nat→S)(k:Nat)(hs:∀ j<k,σ j∈P)(V:Fin (2^k)→S)(hv:allMem P k V) :
 allMem P k (centerL σ k V) := by
 let σ':Nat→S:=fun j=>if j<k then σ j else 0
 have h:∀ j,σ' j∈P:=by intro j; unfold σ'; split_ifs with h; exact hs j h; exact P.zero_mem
 rw [centerL_congr σ σ' k (fun j hj=>by simp [σ',hj])]
 exact centerL_mem P σ' h k V hv
#print axioms centerL_mem_lt
end D6Tag1DnormActual
namespace AtlasSixBridge
open AtlasEmbed AtlasMaskTensor AtlasRaw137 AtlasIntegralBasis D6Tag1DnormActual D6ActualJbase
noncomputable def actualRelativeL (raw:Fin 137→Int) : Fin 16→W :=
 actualL (normInputs raw).2.1 4 (fun j=>enc ((exactStart raw).U j))
lemma actualRelativeL_int (v:Fin 137→Int):
 ∃ L:Fin 16→(Fin 6→Int), actualRelativeL (embed v)=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (L j)) := by
 have hh : 2*(scalar (1/2:ℚ):W)=1 := by
    change 2*scalarHom (1/2:ℚ)=1
    have h : scalarHom (2*(1/2):ℚ)=2*scalarHom (1/2:ℚ) := by
      have h2 : scalarHom (2:ℚ)= (2:W) := map_natCast _ 2
      rw [map_mul,h2]
    rw [←h,show (2*(1/2):ℚ)=1 by norm_num,map_one]
 unfold actualRelativeL
 rw [physSigma_eq]
 simp_rw [encodeU_center]
 rw [actualL_center (scalar (1/2:ℚ)) hh]
 have H:=centerL_mem_lt intOrder (physSigma v) 4 (physSigma_mem v) (fun j=>intEnc (UInteger v j)) (fun j=>⟨_,rfl⟩)
 have H' (j:Fin 16):∃ x:Fin 6→Int, intEnc x=centerL (physSigma v) 4 (fun j=>intEnc (UInteger v j)) j := H j
 choose L hL using H'
 refine ⟨L,?_⟩
 congr 1
 funext j
 exact (hL j).symm
#print axioms actualRelativeL_int
end AtlasSixBridge

namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
def w16 : Fin 16→ℕ := ![16,8,8,4,8,4,4,2,8,4,4,2,4,2,2,1]
lemma sixteenBN (j:Fin 16):16*AtlasMaskTensor.BN j 0=(w16 j:ℚ) := by revert j; decide +kernel
lemma centerZero16 (f:ℚ→+*S)(V:Fin 16→S):
 16*centerEmbed (f (1/2)) 4 V 0=∑ j:Fin 16,(w16 j:S)*V j := by
 rw [center_array16 f,Finset.mul_sum]
 apply Finset.sum_congr rfl; intro j _
 have h:f (16:ℚ)=(16:S) := map_natCast f 16
 rw [←mul_assoc,←h,←map_mul,sixteenBN,map_natCast]
#print axioms centerZero16
end D6Tag1DnormActual
namespace AtlasSixBridge
open AtlasEmbed AtlasMaskTensor AtlasRaw137 AtlasIntegralBasis D6Tag1DnormActual D6ActualJbase
lemma scaled_product_zero_mem (v:Fin 137→Int)(C Z:Fin 16→W)
    (hc:allMem intOrder 4 C)(hz:allMem intOrder 4 Z):
  16*mulAt (normInputs (embed v)).2.1 4 (centerEmbed (scalar (1/2:ℚ)) 4 C)
    (centerEmbed (scalar (1/2:ℚ)) 4 Z) 0∈intOrder := by
 have hh : 2*(scalar (1/2:ℚ):W)=1 := by
    change 2*scalarHom (1/2:ℚ)=1
    have h : scalarHom (2*(1/2):ℚ)=2*scalarHom (1/2:ℚ) := by
      have h2 : scalarHom (2:ℚ)= (2:W) := map_natCast _ 2
      rw [map_mul,h2]
    rw [←h,show (2*(1/2):ℚ)=1 by norm_num,map_one]
 rw [physSigma_eq,mul_transport _ hh]
 change 16*centerEmbed (scalarHom (1/2:ℚ)) 4 (centerMul (physSigma v) 4 C Z) 0∈intOrder
 rw [centerZero16 scalarHom]
 apply intOrder.sum_mem
 intro j _
 let σ':Nat→W:=fun i=>if i<4 then physSigma v i else 0
 have hs:∀ i,σ' i∈intOrder:=by intro i; unfold σ'; split_ifs with h; exact physSigma_mem v i h; exact intOrder.zero_mem
 rw [centerMul_congr (physSigma v) σ' 4 (fun i hi=>by simp [σ',hi])]
 have hw:(w16 j:W)∈intOrder := by
   have ha:scalar ((w16 j:ℤ):ℚ)=(w16 j:W) := by
     change scalarHom ((w16 j:ℤ):ℚ)=_
     rw [Int.cast_natCast,map_natCast]
   rw [←ha]
   exact scalar_mem _
 exact intOrder.mul_mem hw (centerMul_mem intOrder σ' hs 4 C Z hc hz j)
#print axioms scaled_product_zero_mem
end AtlasSixBridge

