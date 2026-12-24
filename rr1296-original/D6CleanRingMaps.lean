import D6AtlasNuCore
namespace AtlasD6RingMap
open AtlasSixBridge D6ActualJbase
variable {R S:Type*} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S]
def vecMap (φ:R→+*S)(x:Fin 6→R):Fin 6→S:=fun i=>φ (x i)
lemma decode_enc (x:Fin 6→R):decode (enc x)=x := enc_inj (enc_decode _)
lemma vec_mul (φ:R→+*S)(x y:Fin 6→R):
 vecMap φ (AtlasSix.mul x y)=AtlasSix.mul (vecMap φ x) (vecMap φ y) := by
 have h2:φ (2:R)=(2:S):=map_natCast φ 2
 funext i;fin_cases i <;> simp [vecMap,AtlasSix.mul,h2]
lemma vec_add (φ:R→+*S)(x y:Fin 6→R):
 vecMap φ (x+y)=vecMap φ x+vecMap φ y := by funext i; simp [vecMap]
lemma vec_zero (φ:R→+*S):vecMap φ (0:Fin 6→R)=0:=by funext i;simp [vecMap]
lemma vec_one (φ:R→+*S):vecMap φ (AtlasSix.one6:Fin 6→R)=AtlasSix.one6:=by
 funext i;fin_cases i <;> simp [vecMap,AtlasSix.one6]
noncomputable def workMap (φ:R→+*S):WorkSix R→+*WorkSix S where
 toFun := fun y=>enc (vecMap φ (decode y))
 map_zero' := by
   rw [←enc_zero,decode_enc,vec_zero,enc_zero]
 map_one' := by
   rw [←enc_one,decode_enc,vec_one,enc_one]
 map_add' a b := by
   have ha:decode (a+b)=decode a+decode b := by
     apply enc_inj; rw [enc_decode,enc_add,enc_decode,enc_decode]
   rw [ha,vec_add,enc_add]
 map_mul' a b := by
   have ha:decode (a*b)=AtlasSix.mul (decode a) (decode b) := by
     apply enc_inj; rw [enc_decode,enc_mul,enc_decode,enc_decode]
   rw [ha,vec_mul,enc_mul]
lemma work_enc (φ:R→+*S)(x:Fin 6→R):workMap φ (enc x)=enc (vecMap φ x) := by
 change enc (vecMap φ (decode (enc x)))=_
 rw [decode_enc]
lemma work_scalar (φ:R→+*S)(r:R):workMap φ (scalar r)=scalar (φ r) := by
 unfold scalar
 rw [work_enc]
 congr 1
 funext i
 fin_cases i <;> simp [vecMap,AtlasSix.one6,Pi.smul_apply,smul_eq_mul]
lemma work_decode (φ:R→+*S)(x:WorkSix R):decode (workMap φ x)=vecMap φ (decode x) := by
 change decode (enc (vecMap φ (decode x)))=_
 rw [decode_enc]
#print axioms workMap
#print axioms work_scalar
#print axioms work_decode
end AtlasD6RingMap
namespace AtlasD6DnormMap
open D6Tag1DnormActual
variable {R S:Type*}[CommRing R][CommRing S]
lemma prefix_map (φ:R→+*S)(t:Nat→R)(k m:Nat):
 φ (maskPrefix t k m)=maskPrefix (φ∘t) k m := by
 induction k with
 | zero => simp [maskPrefix]
 | succ k ih => rw [prefix_next,prefix_next];split_ifs <;> simp [ih]
lemma err_map (φ:R→+*S)(t d n:Nat→R)(k m:Nat):
 φ (maskErr t d n k m)=maskErr (φ∘t) (φ∘d) (φ∘n) k m := by
 induction k with
 | zero => simp [maskErr]
 | succ k ih =>
   rw [maskErr,maskErr]
   split_ifs
   · change φ (extendErr (maskErr t d n k m) (d k) (maskPrefix t k m) (n k))=_
     simp [extendErr,ih,prefix_map]
     rfl
   · exact ih
lemma dev_map (φ:R→+*S)(t:Nat→R)(k:Nat)(A:Fin (2^k)→R):
 φ (devAt t k A)=devAt (φ∘t) k (φ∘A) := by
 simp [devAt,prefix_map]
lemma sq_map (φ:R→+*S)(d:Nat→R)(k:Nat)(A:Fin (2^k)→R):
 φ∘sqAt d k A=sqAt (φ∘d) k (φ∘A) := by
 funext i
 simp only [Function.comp_apply,sqAt,xorSlots,map_sum]
 apply Finset.sum_congr rfl;intro j _
 apply Finset.sum_congr rfl;intro l _
 split_ifs <;> simp [prefix_map]
lemma errAt_map (φ:R→+*S)(t d n:Nat→R)(k:Nat)(A:Fin (2^k)→R):
 φ (errAt t d n k A)=errAt (φ∘t) (φ∘d) (φ∘n) k (φ∘A) := by
 simp only [errAt,map_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 split_ifs <;> simp [prefix_map,err_map]
lemma normW_map (φ:R→+*S)(d:Nat→R)(k:Nat)(A B:Fin (2^k)→R):
 φ∘normW d k A B=normW (φ∘d) k (φ∘A) (φ∘B) := by
 funext i
 simp only [Function.comp_apply,normW,map_sub,map_mul]
 rw [show φ (sqAt d k A i)=sqAt (φ∘d) k (φ∘A) i from congrFun (sq_map φ d k A) i,
     show φ (sqAt d k B i)=sqAt (φ∘d) k (φ∘B) i from congrFun (sq_map φ d k B) i]
lemma normH_map (φ:R→+*S)(t d n:Nat→R)(k:Nat)(A B:Fin (2^k)→R)(H bar:R):
 φ (normNextH t d n k A B H bar)=normNextH (φ∘t) (φ∘d) (φ∘n) k (φ∘A) (φ∘B) (φ H) (φ bar) := by
 simp [normNextH,hnext,extra,dev_map,errAt_map]
theorem actualNO_map (φ:R→+*S)(t d n:Nat→R)(bar:R)(k:Nat)(A:Fin (2^k)→R)(H:R):
 Prod.map φ φ (actualDnormNO t d n bar k A H)=actualDnormNO (φ∘t) (φ∘d) (φ∘n) (φ bar) k (φ∘A) (φ H) := by
 induction k generalizing H with
 | zero => rfl
 | succ k ih =>
   rw [actualDnormNO,actualDnormNO,ih,normW_map,normH_map]
   rfl
#print axioms actualNO_map
end AtlasD6DnormMap