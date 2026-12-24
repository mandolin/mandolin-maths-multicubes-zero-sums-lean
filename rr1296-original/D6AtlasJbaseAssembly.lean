import D6AtlasNuCore
import D6AtlasJbaseFinal
namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
def jStep (d:Nat→S)(k:Nat)(U X:Fin (2^(k+1))→S):Fin (2^k)→S :=
 mulAt d k (lower k U) (lower k X)-d k • mulAt d k (upper k U) (upper k X)
def jHigh (d:Nat→S)(k:Nat)(X Y Z W:Fin (2^(k+1))→S):Fin (2^k)→S :=
 mulAt d k (upper k X) (upper k Y)-mulAt d k (upper k Z) (upper k W)
def jEStep (d:Nat→S)(k:Nat)(U E X Y Z W:Fin (2^(k+1))→S):Fin (2^k)→S :=
 mulAt d k (lower k U) (lower k E)-d k • jHigh d k X Y Z W
def centerJStep (σ:Nat→S)(k:Nat)(U X:Fin (2^(k+1))→S):Fin (2^k)→S :=
 (2:S)•centerMul σ k (lower k U) (lower k X)+centerMul σ k (lower k U) (upper k X)+
 centerMul σ k (upper k U) (lower k X)-(2*σ k)•centerMul σ k (upper k U) (upper k X)
def centerJEStep (σ:Nat→S)(k:Nat)(U E X Y Z W:Fin (2^(k+1))→S):Fin (2^k)→S :=
 centerMul σ k ((2:S)•lower k U+upper k U) ((2:S)•lower k E+upper k E)
 -(4*σ k+1)•(centerMul σ k (upper k X) (upper k Y)-centerMul σ k (upper k Z) (upper k W))
lemma jStep_center (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(U X:Fin (2^(k+1))→S):
 (2:S) • jStep (fun j=>4*σ j+1) k (centerEmbed h (k+1) U) (centerEmbed h (k+1) X) =
 centerEmbed h k (centerJStep σ k U X) := by
  have hsq:4*h^2=1:=by calc _=(2*h)^2:=by ring
                            _=1:=by rw [hh]; simp
  unfold jStep centerJStep
  rw [emb_low,emb_low,emb_high,emb_high]
  simp only [mulAt_addL,mulAt_addR,mulAt_smulL,mulAt_smulR,mul_transport h hh,emb_add,emb_smul,emb_sub]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (centerEmbed h k (centerMul σ k (lower k U) (upper k X)) i+
    centerEmbed h k (centerMul σ k (upper k U) (lower k X)) i)*hh-
    2*σ k*centerEmbed h k (centerMul σ k (upper k U) (upper k X)) i*hsq
lemma jEStep_center (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(U E X Y Z W:Fin (2^(k+1))→S):
 (4:S) • jEStep (fun j=>4*σ j+1) k (centerEmbed h (k+1) U) (centerEmbed h (k+1) E)
    (centerEmbed h (k+1) X) (centerEmbed h (k+1) Y) (centerEmbed h (k+1) Z) (centerEmbed h (k+1) W) =
 centerEmbed h k (centerJEStep σ k U E X Y Z W) := by
  have hsq:4*h^2=1:=by calc _=(2*h)^2:=by ring
                            _=1:=by rw [hh]; simp
  unfold jEStep centerJEStep jHigh
  rw [emb_low,emb_low,emb_high,emb_high,emb_high,emb_high]
  simp only [mulAt_addL,mulAt_addR,mulAt_smulL,mulAt_smulR,mul_transport h hh,emb_add,emb_smul,emb_sub]
  have hm := mul_transport h hh σ k ((2:S)•lower k U+upper k U) ((2:S)•lower k E+upper k E)
  rw [←hm]
  simp only [emb_add,emb_smul,mulAt_addL,mulAt_addR,mulAt_smulL,mulAt_smulR,mul_transport h hh]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (2*centerEmbed h k (centerMul σ k (lower k U) (upper k E)) i+
    2*centerEmbed h k (centerMul σ k (upper k U) (lower k E)) i)*hh+
    (centerEmbed h k (centerMul σ k (upper k U) (upper k E)) i-
      (4*σ k+1)*(centerEmbed h k (centerMul σ k (upper k X) (upper k Y)) i-
      centerEmbed h k (centerMul σ k (upper k Z) (upper k W)) i))*hsq
#print axioms jStep_center
#print axioms jEStep_center
lemma lower_scale (s:S)(k:Nat)(X:Fin (2^(k+1))→S):lower k (s•X)=s•lower k X:=rfl
lemma upper_scale (s:S)(k:Nat)(X:Fin (2^(k+1))→S):upper k (s•X)=s•upper k X:=rfl
lemma jStep_scale (d:Nat→S)(k:Nat)(U X:Fin (2^(k+1))→S)(s:S):
 jStep d k U (s•X)=s•jStep d k U X := by
 unfold jStep
 rw [lower_scale,upper_scale,mulAt_smulR,mulAt_smulR]
 funext i; simp [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]; ring
lemma jEStep_scale (d:Nat→S)(k:Nat)(U E X Y Z W:Fin (2^(k+1))→S)(s:S):
 jEStep d k U (s^2•E) (s•X) (s•Y) (s•Z) (s•W)=s^2•jEStep d k U E X Y Z W := by
 unfold jEStep jHigh
 simp only [lower_scale,upper_scale,mulAt_smulL,mulAt_smulR]
 funext i; simp [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]; ring
lemma jStep_scaled (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(U X:Fin (2^(k+1))→S)
 (u x:Fin (2^(k+1))→S)(s:S)(hu:U=centerEmbed h (k+1) u)(hx:s•X=centerEmbed h (k+1) x):
 (2*s)•jStep (fun j=>4*σ j+1) k U X =centerEmbed h k (centerJStep σ k u x) := by
 rw [←smul_smul,←jStep_scale,hx,hu,jStep_center h hh]
lemma jEStep_scaled (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(U E X Y Z W:Fin (2^(k+1))→S)
 (u e x y z w:Fin (2^(k+1))→S)(s:S)(hu:U=centerEmbed h (k+1) u)
 (he:s^2•E=centerEmbed h (k+1) e)(hx:s•X=centerEmbed h (k+1) x)(hy:s•Y=centerEmbed h (k+1) y)
 (hz:s•Z=centerEmbed h (k+1) z)(hw:s•W=centerEmbed h (k+1) w):
 (2*s)^2•jEStep (fun j=>4*σ j+1) k U E X Y Z W=centerEmbed h k (centerJEStep σ k u e x y z w) := by
 rw [show (2*s)^2=4*s^2 by ring,←smul_smul,←jEStep_scale,hu,he,hx,hy,hz,hw,jEStep_center h hh]
#print axioms jStep_scaled
#print axioms jEStep_scaled
lemma centerJStep_mem (P:Subring S)(σ:Nat→S)(hs:∀ j,σ j∈P)(k:Nat)(U X:Fin (2^(k+1))→S)
 (hu:allMem P _ U)(hx:allMem P _ X):allMem P k (centerJStep σ k U X) := by
 intro i
 have h2:(2:S)∈P:=by exact_mod_cast P.add_mem P.one_mem P.one_mem
 have a:=low_mem P k U hu
 have b:=high_mem P k U hu
 have c:=low_mem P k X hx
 have d:=high_mem P k X hx
 exact P.sub_mem (P.add_mem (P.add_mem (P.mul_mem h2 (centerMul_mem P σ hs k _ _ a c i))
  (centerMul_mem P σ hs k _ _ a d i)) (centerMul_mem P σ hs k _ _ b c i))
  (P.mul_mem (P.mul_mem h2 (hs k)) (centerMul_mem P σ hs k _ _ b d i))
lemma centerJEStep_mem (P:Subring S)(σ:Nat→S)(hs:∀ j,σ j∈P)(k:Nat)(U E X Y Z W:Fin (2^(k+1))→S)
 (hu:allMem P _ U)(he:allMem P _ E)(hx:allMem P _ X)(hy:allMem P _ Y)(hz:allMem P _ Z)(hw:allMem P _ W):
 allMem P k (centerJEStep σ k U E X Y Z W) := by
 intro i
 have h2:(2:S)∈P:=by exact_mod_cast P.add_mem P.one_mem P.one_mem
 have h4:(4:S)∈P:=by
   have h:=P.mul_mem h2 h2
   convert h using 1 <;> ring
 have hu' : allMem P k ((2:S)•lower k U+upper k U):=fun i=>P.add_mem (P.mul_mem h2 (low_mem P k U hu i)) (high_mem P k U hu i)
 have he' : allMem P k ((2:S)•lower k E+upper k E):=fun i=>P.add_mem (P.mul_mem h2 (low_mem P k E he i)) (high_mem P k E he i)
 exact P.sub_mem (centerMul_mem P σ hs k _ _ hu' he' i)
  (P.mul_mem (P.add_mem (P.mul_mem h4 (hs k)) P.one_mem)
   (P.sub_mem (centerMul_mem P σ hs k _ _ (high_mem P k X hx) (high_mem P k Y hy) i)
    (centerMul_mem P σ hs k _ _ (high_mem P k Z hz) (high_mem P k W hw) i)))
#print axioms centerJStep_mem
#print axioms centerJEStep_mem
end D6Tag1DnormActual

namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
structure JState (S:Type*) (k:Nat) where
 U : Fin (2^k)→S
 E : Fin (2^k)→S
 X : Fin (2^k)→S
 Y : Fin (2^k)→S
 Z : Fin (2^k)→S
 W : Fin (2^k)→S
def jDown (d:Nat→S)(k:Nat)(P:JState S (k+1)):JState S k :=
 ⟨normW d k (lower k P.U) (upper k P.U),
 jEStep d k P.U P.E P.X P.Y P.Z P.W,
 jStep d k P.U P.X,jStep d k P.U P.Y,jStep d k P.U P.Z,jStep d k P.U P.W⟩
def centerDown (σ:Nat→S)(k:Nat)(P:JState S (k+1)):JState S k :=
 ⟨centerW σ k (lower k P.U) (upper k P.U),
 centerJEStep σ k P.U P.E P.X P.Y P.Z P.W,
 centerJStep σ k P.U P.X,centerJStep σ k P.U P.Y,centerJStep σ k P.U P.Z,centerJStep σ k P.U P.W⟩
structure JRel (h s:S)(k:Nat)(P Q:JState S k):Prop where
 hU:P.U=centerEmbed h k Q.U
 hE:s^2•P.E=centerEmbed h k Q.E
 hX:s•P.X=centerEmbed h k Q.X
 hY:s•P.Y=centerEmbed h k Q.Y
 hZ:s•P.Z=centerEmbed h k Q.Z
 hW:s•P.W=centerEmbed h k Q.W
lemma down_rel (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(s:S)(P Q:JState S (k+1))
 (H:JRel h s (k+1) P Q):
 JRel h (2*s) k (jDown (fun j=>4*σ j+1) k P) (centerDown σ k Q) := by
 constructor
 · change normW (fun j=>4*σ j+1) k (lower k P.U) (upper k P.U)=_
   rw [H.hU,emb_low,emb_high,normW_transport h hh]
   rfl
 · exact jEStep_scaled h hh σ k _ _ _ _ _ _ _ _ _ _ _ _ s H.hU H.hE H.hX H.hY H.hZ H.hW
 · exact jStep_scaled h hh σ k _ _ _ _ s H.hU H.hX
 · exact jStep_scaled h hh σ k _ _ _ _ s H.hU H.hY
 · exact jStep_scaled h hh σ k _ _ _ _ s H.hU H.hZ
 · exact jStep_scaled h hh σ k _ _ _ _ s H.hU H.hW
def jIter (d:Nat→S):(k:Nat)→JState S k→JState S 0
 | 0,P=>P
 | k+1,P=>jIter d k (jDown d k P)
def centerIter (σ:Nat→S):(k:Nat)→JState S k→JState S 0
 | 0,P=>P
 | k+1,P=>centerIter σ k (centerDown σ k P)
lemma iter_rel (h:S)(hh:2*h=1)(σ:Nat→S)(k:Nat)(s:S)(P Q:JState S k)
 (H:JRel h s k P Q):
 JRel h ((2:S)^k*s) 0 (jIter (fun j=>4*σ j+1) k P) (centerIter σ k Q) := by
 induction k generalizing s with
 | zero=>simpa [jIter,centerIter] using H
 | succ k ih =>
   rw [jIter,centerIter,show (2:S)^(k+1)*s=2^k*(2*s) by ring]
   exact ih _ _ _ (down_rel h hh σ k s P Q H)
structure JMem (P:Subring S)(k:Nat)(Q:JState S k):Prop where
 hU:allMem P k Q.U
 hE:allMem P k Q.E
 hX:allMem P k Q.X
 hY:allMem P k Q.Y
 hZ:allMem P k Q.Z
 hW:allMem P k Q.W
lemma centerDown_mem (P:Subring S)(σ:Nat→S)(hs:∀ j,σ j∈P)(k:Nat)(Q:JState S (k+1))
 (H:JMem P (k+1) Q):JMem P k (centerDown σ k Q) := by
 constructor
 · exact centerW_mem P σ hs k _ _ (low_mem P k Q.U H.hU) (high_mem P k Q.U H.hU)
 · exact centerJEStep_mem P σ hs k _ _ _ _ _ _ H.hU H.hE H.hX H.hY H.hZ H.hW
 · exact centerJStep_mem P σ hs k _ _ H.hU H.hX
 · exact centerJStep_mem P σ hs k _ _ H.hU H.hY
 · exact centerJStep_mem P σ hs k _ _ H.hU H.hZ
 · exact centerJStep_mem P σ hs k _ _ H.hU H.hW
lemma centerIter_mem (P:Subring S)(σ:Nat→S)(hs:∀ j,σ j∈P)(k:Nat)(Q:JState S k)
 (H:JMem P k Q):JMem P 0 (centerIter σ k Q) := by
 induction k with
 | zero=>exact H
 | succ k ih=>exact ih _ (centerDown_mem P σ hs k Q H)
#print axioms iter_rel
#print axioms centerIter_mem
end D6Tag1DnormActual

namespace D6Tag1DnormActual
variable {S:Type*} [CommRing S]
lemma centerDown_congr (σ σ':Nat→S)(k:Nat)(h:∀ j<k+1,σ j=σ' j)(Q:JState S (k+1)):
 centerDown σ k Q=centerDown σ' k Q := by
 have h' : ∀ i<k,σ i=σ' i:=fun i hi=>h i (Nat.lt_succ_of_lt hi)
 have hk:=h k (Nat.lt_succ_self _)
 unfold centerDown centerW centerJStep centerJEStep
 simp_rw [centerMul_congr σ σ' k h',hk]
lemma centerIter_congr (σ σ':Nat→S)(k:Nat)(h:∀ j<k,σ j=σ' j)(Q:JState S k):
 centerIter σ k Q=centerIter σ' k Q := by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [centerIter,centerIter,centerDown_congr σ σ' k h]
   exact ih (fun j hj=>h j (Nat.lt_succ_of_lt hj)) _
lemma centerIter_mem_lt (P:Subring S)(σ:Nat→S)(k:Nat)(hs:∀ j<k,σ j∈P)(Q:JState S k)
 (H:JMem P k Q):JMem P 0 (centerIter σ k Q) := by
 let σ':Nat→S := fun j=>if j<k then σ j else 0
 have h:∀ j,σ' j∈P:=by intro j; unfold σ'; split_ifs with H; exact hs j H; exact P.zero_mem
 rw [centerIter_congr σ σ' k (fun j hj=>by simp [σ',hj])]
 exact centerIter_mem P σ' h k Q H
#print axioms centerIter_mem_lt
end D6Tag1DnormActual

namespace AtlasSixBridge
open AtlasEmbed AtlasRaw137 AtlasIntegralBasis D6Tag1DnormActual D6ActualJbase AtlasJbaseFinal
lemma decode_int_physical (w:W)(h:w∈intOrder):
 ∃ u:Fin 6→ℤ,decode w=oldPhys (fun i=>(u i:ℚ)) := by
 obtain ⟨u,hu⟩:=h
 refine ⟨u,?_⟩
 apply enc_inj
 rw [enc_decode,←hu]
 unfold intEnc oldPhys old castVec AtlasJbaseFinal.old2 AtlasIntegralBasis.k2
 congr 1
 funext i
 fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring
lemma decode_scalar_mul (a:ℚ)(w:W):
 decode (scalar a*w)=a•decode w := by
 apply enc_inj
 rw [enc_decode,enc_smul,enc_decode]
lemma decode_num16 (w:W):decode (16*w)=(16:ℚ)•decode w := by
 have h:scalarHom (16:ℚ)=(16:W):=map_natCast _ 16
 rw [←h]
 exact decode_scalar_mul _ _
lemma decode_num256 (w:W):decode (256*w)=(256:ℚ)•decode w := by
 have h:scalarHom (256:ℚ)=(256:W):=map_natCast _ 256
 rw [←h]
 exact decode_scalar_mul _ _
noncomputable def actualJbase (v:Fin 137→ℤ)(P:JState W 4):ℚ :=
 let R:=jIter (normInputs (embed v)).2.1 4 P
 finalRaw (decode (R.U 0)) (decode (R.E 0)) (decode (R.X 0)) (decode (R.Y 0)) (decode (R.Z 0)) (decode (R.W 0))
lemma finalRaw_scale (U E X Y Z W:Fin 6→ℚ)(s:ℚ):
 finalRaw U (s^2•E) (s•X) (s•Y) (s•Z) (s•W)=s^2*finalRaw U E X Y Z W := by
 unfold finalRaw
 have h1:=linRaw_scale U E (1:ℚ) (s^2)
 have h2:=bilinRaw_scale U X Y (1:ℚ) s s
 have h3:=bilinRaw_scale U Z W (1:ℚ) s s
 simp only [one_smul,one_pow,one_mul] at h1 h2 h3
 rw [h1,h2,h3]
 ring
lemma actualJbase_scaled_int (v:Fin 137→ℤ)(P Q:JState W 4)
 (hp:JRel (scalar (1/2:ℚ)) 1 4 P Q)(hq:JMem intOrder 4 Q):
 ∃ n:ℤ,256*actualJbase v P=(n:ℚ) := by
 have hh : 2*(scalar (1/2:ℚ):W)=1 := by
    change 2*scalarHom (1/2:ℚ)=1
    have h : scalarHom (2*(1/2):ℚ)=2*scalarHom (1/2:ℚ) := by
      have h2 : scalarHom (2:ℚ)= (2:W) := map_natCast _ 2
      rw [map_mul,h2]
    rw [←h,show (2*(1/2):ℚ)=1 by norm_num,map_one]
 let R:=jIter (normInputs (embed v)).2.1 4 P
 let T:=centerIter (physSigma v) 4 Q
 have H:=iter_rel (scalar (1/2:ℚ)) hh (physSigma v) 4 1 P Q hp
 have Hm:=centerIter_mem_lt intOrder (physSigma v) 4 (physSigma_mem v) Q hq
 have hr : JRel (scalar (1/2:ℚ)) (16:W) 0 R T := by
   unfold R T
   rw [physSigma_eq]
   simpa only [one_mul,mul_one,show (2:W)^4=16 by norm_num] using H
 have Hu: R.U 0∈intOrder := by
   have h:=congrFun hr.hU 0
   change R.U 0=T.U 0 at h
   rw [h]; exact Hm.hU 0
 have He: 256*R.E 0∈intOrder := by
   have h:=congrFun hr.hE 0
   change (16:W)^2*R.E 0=T.E 0 at h
   have h16 : (16:W)^2=256 := by norm_num
   rw [h16] at h
   rw [h]; exact Hm.hE 0
 have Hx:16*R.X 0∈intOrder := by
   have h:=congrFun hr.hX 0
   change 16*R.X 0=T.X 0 at h
   rw [h]; exact Hm.hX 0
 have Hy:16*R.Y 0∈intOrder := by
   have h:=congrFun hr.hY 0
   change 16*R.Y 0=T.Y 0 at h
   rw [h]; exact Hm.hY 0
 have Hz:16*R.Z 0∈intOrder := by
   have h:=congrFun hr.hZ 0
   change 16*R.Z 0=T.Z 0 at h
   rw [h]; exact Hm.hZ 0
 have Hw:16*R.W 0∈intOrder := by
   have h:=congrFun hr.hW 0
   change 16*R.W 0=T.W 0 at h
   rw [h]; exact Hm.hW 0
 obtain ⟨u,hu⟩:=decode_int_physical _ Hu
 obtain ⟨e,he⟩:=decode_int_physical _ He
 obtain ⟨x,hx⟩:=decode_int_physical _ Hx
 obtain ⟨y,hy⟩:=decode_int_physical _ Hy
 obtain ⟨z,hz⟩:=decode_int_physical _ Hz
 obtain ⟨w,hw⟩:=decode_int_physical _ Hw
 obtain ⟨n,hn⟩:=finalRaw_int_closed u e x y z w
 refine ⟨n,?_⟩
 rw [←hn,←hu,←he,←hx,←hy,←hz,←hw]
 simp_rw [decode_num16,decode_num256]
 have h:=finalRaw_scale (decode (R.U 0)) (decode (R.E 0)) (decode (R.X 0)) (decode (R.Y 0)) (decode (R.Z 0)) (decode (R.W 0)) 16
 norm_num at h
 change 256*finalRaw (decode (R.U 0)) (decode (R.E 0)) (decode (R.X 0)) (decode (R.Y 0)) (decode (R.Z 0)) (decode (R.W 0)) = _
 exact h.symm
#print axioms actualJbase_scaled_int
lemma actualQ_scaled_int (v:Fin 137→ℤ)(P Q:JState W 4)
 (hp:JRel (scalar (1/2:ℚ)) 1 4 P Q)(hq:JMem intOrder 4 Q):
 ∃ n:ℤ,256*((exactStart (embed v)).r*actualJbase v P)=(n:ℚ) := by
 obtain ⟨n,hn⟩:=actualJbase_scaled_int v P Q hp hq
 refine ⟨rInt v*n,?_⟩
 rw [r_exact,Int.cast_mul,←hn]
 ring
#print axioms actualQ_scaled_int
end AtlasSixBridge
namespace AtlasJbaseWrap
def IsInt (x:ℚ):Prop:=∃ z:ℤ,x=(z:ℚ)
lemma IsInt.add {x y:ℚ}(hx:IsInt x)(hy:IsInt y):IsInt (x+y):=by
 obtain ⟨a,rfl⟩:=hx; obtain ⟨b,rfl⟩:=hy; exact ⟨a+b,by simp⟩
lemma IsInt.sub {x y:ℚ}(hx:IsInt x)(hy:IsInt y):IsInt (x-y):=by
 obtain ⟨a,rfl⟩:=hx; obtain ⟨b,rfl⟩:=hy; exact ⟨a-b,by simp⟩
lemma IsInt.mul {x y:ℚ}(hx:IsInt x)(hy:IsInt y):IsInt (x*y):=by
 obtain ⟨a,rfl⟩:=hx; obtain ⟨b,rfl⟩:=hy; exact ⟨a*b,by simp⟩
lemma wrapQu (u b q1 q2:ℚ)(hu:IsInt (16*u))(hb:IsInt (16*b))(h1:IsInt (256*q1))(h2:IsInt (256*q2)):
 IsInt (4096*(u*q1+b*q2)) := by
 have H:=(hu.mul h1).add (hb.mul h2)
 convert H using 1 <;> ring
lemma wrapQi (q:ℚ)(h:IsInt (256*q)):IsInt (256*q) := h
def wrapEc (aa ab ac ad d cj r Bj mu s lm b q1 q2 q3 q4 q5 q6:ℚ):ℚ :=
 (aa*mu+ab*s)*q1+ac*s*q2+ad*s*q3+d*((lm-cj*b)*q4+b*q5+(r*Bj*b-cj*lm)*q6)
lemma wrapEc_int (aa ab ac ad d cj r Bj mu s lm b q1 q2 q3 q4 q5 q6:ℚ)
 (ha:IsInt aa)(hab:IsInt ab)(hac:IsInt ac)(had:IsInt ad)(hd:IsInt d)(hcj:IsInt cj)(hr:IsInt r)(hBj:IsInt Bj)
 (hm:IsInt (16*mu))(hs:IsInt (16*s))(hl:IsInt (16*lm))(hb:IsInt (16*b))
 (h1:IsInt (256*q1))(h2:IsInt (256*q2))(h3:IsInt (256*q3))(h4:IsInt (256*q4))(h5:IsInt (256*q5))(h6:IsInt (256*q6)):
 IsInt (4096*wrapEc aa ab ac ad d cj r Bj mu s lm b q1 q2 q3 q4 q5 q6) := by
  have H:=((((ha.mul hm).add (hab.mul hs)).mul h1).add ((hac.mul hs).mul h2)).add ((had.mul hs).mul h3)
  have H2:=hd.mul ((((hl.sub (hcj.mul hb)).mul h4).add (hb.mul h5)).add ((((hr.mul hBj).mul hb).sub (hcj.mul hl)).mul h6))
  have HH:=H.add H2
  convert HH using 1 <;> unfold wrapEc <;> ring
#print axioms wrapQu
#print axioms wrapEc_int
end AtlasJbaseWrap

