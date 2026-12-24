import D6FIntegralLits
import D6FNatOldRows
import D6FLeft28
namespace GammaActualIntegralFixedHandoff
open GammaActualKxLane GammaActualFixedBasis GammaActualFixedNorExpr GammaActualFixedCorporate
open GammaActualIntegralLiterals GammaActualAllFixedNat GammaIntegralJetRows GammaActualFixedOneReplay Polynomial Matrix
variable {K r j : Type*} [Field K] [CharZero K] [Fintype r] [Fintype j]

noncomputable def hExpr (x : Tag) : PolyExpr K :=
  actualHexpr (flag x.b0) (flag x.b2) (flag x.b3) x.b4 x.b5 x.b6 x.b7 x.l
noncomputable def prodH (x : Tag) (u i : K) : K[X] :=
  (((X:K[X])^3)^(flag x.b0))*GammaFixedSupportCoprime.midB^(flag x.b2)*
    ((X:K[X])^6+C (16*i)*X^3-64)^(flag x.b3)*GammaFixedSupportCoprime.g5^x.b4*
    GammaFixedSupportCoprime.g6^x.b5*(GammaActualG7G8.D (C u))^x.b6*
    (GammaActualG7G8.reflectX (GammaActualG7G8.D (C u)))^x.b7*GammaFixedSupportCoprime.g9^x.l
noncomputable def nExpr (ab : r→Nat×Nat) (B : Matrix r j (Six K)) (a : j→K) : PolyExpr K :=
  actualNor integralP (actualPackExpr ab (fixedStartExpr B a) 0)
    (actualPackExpr ab (fixedStartExpr B a) 1) (actualPackExpr ab (fixedStartExpr B a) 2)
noncomputable def normP (ab : r→Nat×Nat) (c : r→K) : K[X] :=
  GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP (pack ab c 0) (pack ab c 1) (pack ab c 2)

theorem eval_norm_actual (ab : r→Nat×Nat) (B : Matrix r j (Six K)) (a : j→K)
    (u i q : K) :
    evalAgree (fun t=>t.ev u i q) (nExpr ab B a) (normP ab (fixedStart u i B a)) ∧
    evalAgree (fun t=>value u i t.c) (nExpr ab B a) (normP ab (fixedStart u i B a)) := by
  obtain ⟨h0,_,h0',_⟩ := all_lit u i q
  have p0 := (evaluation_of_actual_literals _ u i h0 (fun a b c d=>(kx_eval a b c d u i q).1)).1
  have p1 := (evaluation_of_actual_literals _ u i h0' (fun a b c d=>(kx_eval a b c d u i q).2)).1
  obtain ⟨hprod,hgeo⟩ := actual_same_nor_from_fixed ab B a integralP _ u i q
  let c := fixedStart u i B a
  have hEq : normP ab c =
      (pack ab c 0)^3+GammaFixedActualG2.sourceP*((pack ab c 1)^3+GammaFixedActualG2.sourceP*(pack ab c 2)^3)-
      C 3*((pack ab c 0*pack ab c 1)*(pack ab c 2*GammaFixedActualG2.sourceP)) := by
    unfold normP GammaFixedActualG2.sourceNorm
    ring
  change evalAgree _ (nExpr ab B a) (normP ab c) ∧ evalAgree _ (nExpr ab B a) (normP ab c)
  rw [hEq]
  exact ⟨hprod p0,hgeo p1⟩

theorem eval_h_actual (x : Tag) (u i q : K) :
    evalAgree (fun t=>t.ev u i q) (hExpr x) (prodH x u i) ∧
    (i^2= -1 → evalAgree (fun t=>value u i t.c) (hExpr x) (x.H u i)) := by
  obtain ⟨h0,_,h0',_⟩ := all_lit u i q
  constructor
  · exact actualHexpr_eval _ u i h0 (fun a b c d=>(kx_eval a b c d u i q).1) (flag x.b0) (flag x.b2) (flag x.b3) x.b4 x.b5 x.b6 x.b7 x.l 
  · intro hi
    exact actualHexpr_exact_conjugate _ u i hi h0' (fun a b c d=>(kx_eval a b c d u i q).2) (flag x.b0) (flag x.b2) (flag x.b3) x.b4 x.b5 x.b6 x.b7 x.l

theorem actual_cut_to_trim (P : K[X]) (m : Nat) : actualCut P m=GammaFixedActualG2.trim P m := by
  ext j
  rw [actualCut_coeff,GammaFixedActualG2.trim_coeff]

theorem actual_cut_root_zero (x : Tag) (ab : r→Nat×Nat) (c : r→K)
    (u i : K) (hu : u^3=2) (hi : i^2= -1) (hm : (x.H u i).Monic)
    (old : OldRows u i x ab c) :
    (actualCut (normP ab c) (x.dH+28))%ₘ (x.H u i)=0 := by
  rw [actual_cut_to_trim]
  have H := actual_Fixed_start_from_master (RingHom.id K) (normP ab c) (x.H u i) hm
    u i hu hi x ab c old (by rw [Polynomial.map_id]; rfl) (by rw [Polynomial.map_id])
  simpa only [Polynomial.map_id] using H.1


def Sized (p : K[X]) (n : Nat) := p.Monic ∧ p.natDegree=n
private theorem sz_mul {p q : K[X]} {n m : Nat} (hp : Sized p n) (hq : Sized q m) :
    Sized (p*q) (n+m) := by
  refine ⟨hp.1.mul hq.1,?_⟩
  rw [natDegree_mul hp.1.ne_zero hq.1.ne_zero,hp.2,hq.2]
private theorem sz_pow {p : K[X]} {n : Nat} (hp : Sized p n) (k : Nat) :
    Sized (p^k) (n*k) := by
  exact ⟨hp.1.pow _, by rw [natDegree_pow,hp.2,Nat.mul_comm]⟩
private theorem sz_X_const (n : Nat) (a : K) (hn : n≠0) : Sized ((X:K[X])^n+C a) n :=
  ⟨monic_X_pow_add_C _ hn,natDegree_X_pow_add_C⟩
private theorem sz_X_lower (n : Nat) (A : K[X]) (hn : A.natDegree<n) : Sized ((X:K[X])^n+A) n := by
  refine ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hn)),?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rwa [natDegree_X_pow]
private theorem sz_under (a b : K) (m n : Nat) (h : m<n) :
    Sized ((X:K[X])^n+C a*X^m+C b) n := by
  rw [add_assoc]
  apply sz_X_lower
  have H : (C a*X^m+C b).natDegree ≤ m := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_C_mul_X_pow_le ..
    · simp
  exact H.trans_lt h

theorem prodH_sized (x : Tag) (u i : K) : Sized (prodH x u i) x.dH := by
  have H1 : Sized ((X:K[X])^3) 3 := ⟨monic_X_pow _,natDegree_X_pow _⟩
  have H3 : Sized (GammaFixedSupportCoprime.midB : K[X]) 6 := by
    simpa [GammaFixedSupportCoprime.midB,map_ofNat] using sz_X_const (K:=K) 6 64 (by decide)
  have H4 : Sized ((X:K[X])^6+C (16*i)*X^3-64) 6 := by
    simpa [sub_eq_add_neg,map_ofNat] using sz_under (K:=K) (16*i) (-64) 3 6 (by decide)
  have H5 : Sized (GammaFixedSupportCoprime.g5 : K[X]) 1 := by
    simpa [GammaFixedSupportCoprime.g5,map_ofNat] using sz_X_const (K:=K) 1 2 (by decide)
  have H6 : Sized (GammaFixedSupportCoprime.g6 : K[X]) 2 := by
    simpa [GammaFixedSupportCoprime.g6,map_ofNat] using sz_under (K:=K) 2 4 1 2 (by decide)
  have H7 : Sized (GammaActualG7G8.D (C u)) 4 := GammaActualQuarticDMonic.D_actual_monic_degree u
  have H8 : Sized (GammaActualG7G8.reflectX (GammaActualG7G8.D (C u))) 4 :=
    GammaActualQuarticDMonic.D_reflected_monic_degree u
  have H9 : Sized (GammaFixedSupportCoprime.g9 : K[X]) 1 := by
    simpa [GammaFixedSupportCoprime.g9,sub_eq_add_neg,map_ofNat] using sz_X_const (K:=K) 1 (-2) (by decide)
  simpa only [Tag.dH,prodH,one_mul] using
    sz_mul (sz_mul (sz_mul (sz_mul (sz_mul (sz_mul (sz_mul
      (sz_pow H1 (flag x.b0)) (sz_pow H3 (flag x.b2))) (sz_pow H4 (flag x.b3)))
        (sz_pow H5 x.b4)) (sz_pow H6 x.b5)) (sz_pow H7 x.b6)) (sz_pow H8 x.b7)) (sz_pow H9 x.l)

theorem exactH_eq_prodH (x : Tag) (u i : K) (hi : i^2= -1) :
    x.H u i=prodH x u i := by
  have h : (GammaFixedSupportCoprime.g4 i)^2=((X:K[X])^6+C (16*i)*X^3-64) := by
    have h0 := actual_four_only_exact i 0 0 (by simpa using hi)
    simpa using h0
  unfold Tag.H GammaActualFixedStartJoined.actualH prodH
  rw [pow_mul (X:K[X]) 3 (flag x.b0),pow_mul (GammaFixedSupportCoprime.g4 i) 2 (flag x.b3),
    h,GammaFixedSupportCoprime.Dr_actual]
  rfl

theorem actual_fixed_source_left_error (x : Tag) (ab : r→Nat×Nat)
    (B : Matrix r j (Six K)) (a : j→K) (k : Nat) (q u0 i0 eu ei u i w : K)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hw : w^3=1) (hw' : w≠1)
    (hOld : ∀ a' b':K, (a'=u ∨ a'=u*w ∨ a'=u*w^2) → (b'=i ∨ b'= -i) →
       OldRows a' b' x ab (fixedStart a' b' B a))
    :
    ((actualCut (normP ab (fixedStart u0 i0 B a)) (x.dH+28))%ₘ (prodH x u0 i0)).coeff k =
      q*((actualDV (hExpr x) x.dH (actualTake (nExpr ab B a) (x.dH+28)) 28 k).replay u0 i0 q eu ei).e := by
  apply actual_left_28_at_q (hExpr x) (nExpr ab B a) x.dH k q u0 i0 eu ei u i w
    hU0 hI0 hu hi hw hw' _ _ (prodH_sized x u0 i0).1 (prodH_sized x u0 i0).2 (eval_h_actual x u0 i0 q).1 (eval_norm_actual ab B a u0 i0 q).1
  intro s t hs ht
  have hs' : s^3=2 := by
    rcases hs with rfl|rfl|rfl
    · exact hu
    · rw [mul_pow,hu,hw,mul_one]
    · rw [mul_pow,hu,←pow_mul,show (2*3:Nat)=3*2 by decide,pow_mul,hw,one_pow,mul_one]
  have ht' : t^2= -1 := by rcases ht with rfl|rfl <;> simpa using hi
  have hh := prodH_sized x s t
  rw [←exactH_eq_prodH x s t ht'] at hh
  obtain ⟨hmon,hd⟩ := hh
  refine ⟨x.H s t,normP ab (fixedStart s t B a),hmon,hd,
    (eval_h_actual x s t q).2 ht',(eval_norm_actual ab B a s t q).2,?_⟩
  rw [actual_cut_root_zero x ab _ s t hs' ht' hmon (hOld s t hs ht),coeff_zero]

#print axioms GammaActualIntegralFixedHandoff.actual_fixed_source_left_error

theorem actual_high_exact_root_zero (x : Tag) (ab : r→Nat×Nat) (c : r→K)
    (u i : K) (hu : u^3=2) (hi : i^2= -1) (hm : (x.H u i).Monic)
    (old : OldRows u i x ab c) (k : Nat) (hk : x.dH+28≤k) :
    (normP ab c).coeff k=0 := by
  have H := actual_Fixed_start_from_master (RingHom.id K) (normP ab c) (x.H u i) hm
    u i hu hi x ab c old (by rw [Polynomial.map_id]; rfl) (by rw [Polynomial.map_id])
  have C := congrArg (fun p:K[X]=>p.coeff k) H.2
  simp only [Polynomial.map_id,coeff_sub,GammaFixedActualG2.trim_coeff,if_neg (Nat.not_lt.mpr hk),
    sub_zero,coeff_zero] at C
  exact C

theorem actual_fixed_source_high_error (x : Tag) (ab : r→Nat×Nat) (B : Matrix r j (Six K)) (a : j→K)
    (k : Nat) (hk : x.dH+28≤k) (q u0 i0 eu ei u i w : K)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hw : w^3=1) (hw' : w≠1)
    (hOld : ∀ a' b':K, (a'=u ∨ a'=u*w ∨ a'=u*w^2) → (b'=i ∨ b'= -i) →
       OldRows a' b' x ab (fixedStart a' b' B a)) :
    (normP ab (fixedStart u0 i0 B a)).coeff k =
      q*((nExpr ab B a k).replay u0 i0 q eu ei).e := by
  have H (s t : K) (hs : s=u ∨ s=u*w ∨ s=u*w^2) (ht : t=i ∨ t= -i) :
      (nExpr ab B a k).eval (fun z=>value s t z.c)=0 := by
    have hs' : s^3=2 := by
      rcases hs with rfl|rfl|rfl
      · exact hu
      · rw [mul_pow,hu,hw,mul_one]
      · rw [mul_pow,hu,←pow_mul,show (2*3:Nat)=3*2 by decide,pow_mul,hw,one_pow,mul_one]
    have ht' : t^2= -1 := by rcases ht with rfl|rfl <;> simpa using hi
    have hm : (x.H s t).Monic := by rw [exactH_eq_prodH x s t ht']; exact (prodH_sized x s t).1
    rw [(eval_norm_actual ab B a s t q).2 k]
    exact actual_high_exact_root_zero x ab _ s t hs' ht' hm (hOld s t hs ht) k hk
  rw [←(eval_norm_actual ab B a u0 i0 q).1 k]
  exact GammaActualKxUnified.actual_same_expression_q_pull _ q u0 i0 eu ei u i w
    hU0 hI0 hu hi hw hw'
    (H u i (Or.inl rfl) (Or.inl rfl)) (H u (-i) (Or.inl rfl) (Or.inr rfl))
    (H (u*w) i (Or.inr (Or.inl rfl)) (Or.inl rfl))
    (H (u*w) (-i) (Or.inr (Or.inl rfl)) (Or.inr rfl))
    (H (u*w^2) i (Or.inr (Or.inr rfl)) (Or.inl rfl))
    (H (u*w^2) (-i) (Or.inr (Or.inr rfl)) (Or.inr rfl))

#print axioms GammaActualIntegralFixedHandoff.actual_fixed_source_high_error

theorem actual_fixed_merged_error (x : Tag) (ab : r→Nat×Nat) (B : Matrix r j (Six K)) (a : j→K)
    (k : Nat) (q u0 i0 eu ei u i w : K)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hw : w^3=1) (hw' : w≠1)
    (hOld : ∀ a' b':K, (a'=u ∨ a'=u*w ∨ a'=u*w^2) → (b'=i ∨ b'= -i) →
       OldRows a' b' x ab (fixedStart a' b' B a)) :
    let H := prodH x u0 i0
    let N := normP ab (fixedStart u0 i0 B a)
    let top := x.dH+28
    let Q := (actualCut N top)/ₘ H
    (N-H*Q).coeff k = q*(if k<x.dH then
      ((actualDV (hExpr x) x.dH (actualTake (nExpr ab B a) top) 28 k).replay u0 i0 q eu ei).e
      else if top≤k then ((nExpr ab B a k).replay u0 i0 q eu ei).e else 0) := by
  let H := prodH x u0 i0
  let N := normP ab (fixedStart u0 i0 B a)
  let top := x.dH+28
  let S := actualCut N top
  let Q := S/ₘ H
  let R := S%ₘ H
  have h0 : H.Monic := (prodH_sized x u0 i0).1
  have hD : H.natDegree=x.dH := (prodH_sized x u0 i0).2
  have hsum : R+H*Q=S := modByMonic_add_div _ _
  have hpoly : N-H*Q = (N-S)+R := by linear_combination -hsum
  have hcoef : (N-H*Q).coeff k = N.coeff k-S.coeff k+R.coeff k := by
    rw [hpoly,coeff_add,coeff_sub]
  change (N-H*Q).coeff k = _
  rw [hcoef]
  have hS : S.coeff k = if k<top then N.coeff k else 0 := actualCut_coeff _ _ _
  by_cases hlow : k<x.dH
  · have hcut : k<top := by dsimp [top];omega
    rw [hS,if_pos hcut,sub_self,zero_add,if_pos hlow]
    exact actual_fixed_source_left_error x ab B a k q u0 i0 eu ei u i w hU0 hI0 hu hi hw hw' hOld
  · have hdeg : R.degree<(x.dH:WithBot Nat) := by
      have hd := degree_modByMonic_lt S h0
      rw [degree_eq_natDegree h0.ne_zero,hD] at hd
      exact hd
    have hdg : R.degree<(k:WithBot Nat) := lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (Nat.le_of_not_gt hlow))
    have hz : R.coeff k=0 := coeff_eq_zero_of_degree_lt hdg
    rw [hz,add_zero,if_neg hlow]
    by_cases hh : top≤k
    · rw [hS,if_neg (Nat.not_lt.mpr hh),sub_zero,if_pos hh]
      exact actual_fixed_source_high_error x ab B a k hh q u0 i0 eu ei u i w hU0 hI0 hu hi hw hw' hOld
    · rw [hS,if_pos (Nat.lt_of_not_ge hh),sub_self,if_neg hh,mul_zero]

#print axioms GammaActualIntegralFixedHandoff.actual_fixed_merged_error
end GammaActualIntegralFixedHandoff

namespace GammaActualFixedQuotient
open GammaActualKxLane GammaActualFixedOneReplay Polynomial
variable {K : Type*} [Field K] [CharZero K]
noncomputable def recordedDiv (D : K[X]) (d : Nat) (P : K[X]) : Nat→K[X]
  | 0 => 0
  | n+1 => C (P.coeff (d+n))*X^n+recordedDiv D d (stepP D P d n) n
theorem actual_record_equation (D : K[X]) (d : Nat) (P : K[X]) (n : Nat) :
    actualDVP D P d n+D*recordedDiv D d P n=P := by
  induction n generalizing P with
  | zero => simp [actualDVP,recordedDiv]
  | succ n ih =>
    change actualDVP D (stepP D P d n) d n+
      D*(C (P.coeff (d+n))*X^n+recordedDiv D d (stepP D P d n) n)=P
    have H := ih (stepP D P d n)
    unfold stepP at H ⊢
    linear_combination H

noncomputable def recordedQCoeff (D : ℕ→Expr K) (d : Nat) (src : ℕ→Expr K) : Nat→Nat→Expr K
  | 0,_ => lit0
  | n+1,k => if k=n then src (d+n) else recordedQCoeff D d (monicRow D d n src) n k

theorem actual_record_bounds (D : K[X]) (d : Nat) (P : K[X]) (n : Nat) (k : Nat) (hk : n≤k) :
    (recordedDiv D d P n).coeff k=0 := by
  induction n generalizing P with
  | zero => simp [recordedDiv]
  | succ n ih =>
    have hin : n≤k := by omega
    have hne : k≠n := by omega
    simp only [recordedDiv,coeff_add,coeff_C_mul_X_pow,if_neg hne,zero_add]
    exact ih _ hin
theorem actual_record_eval (lit : Pair K→K) (h0 : lit ⟨fun _=>0,0⟩=0)
    (D src : ℕ→Expr K) (d n : Nat) (D0 P0 : K[X])
    (hD : ∀j,(D j).eval lit=D0.coeff j) (hP : ∀j,(src j).eval lit=P0.coeff j) (k : Nat) :
    (recordedQCoeff D d src n k).eval lit=(recordedDiv D0 d P0 n).coeff k := by
  induction n generalizing src P0 with
  | zero => simp [recordedQCoeff,recordedDiv,eval_zero lit h0]
  | succ n ih =>
    simp only [recordedQCoeff,recordedDiv,coeff_add,coeff_C_mul_X_pow]
    by_cases hk : k=n
    · subst k
      rw [if_pos rfl,if_pos rfl,hP,actual_record_bounds D0 d _ n n (Nat.le_refl _),add_zero]
    · rw [if_neg hk,if_neg hk,zero_add]
      exact ih (monicRow D d n src) (stepP D0 P0 d n)
        (fun j=>by rw [monicRow_eval,stepP_coeff,hP,hP,hD])

theorem actual_recorded_divide (D : K[X]) (d : Nat) (P : K[X]) (n : Nat)
    (hm : D.Monic) (hd : D.natDegree=d) (hp : P.degree<((d+n:Nat):WithBot Nat)) :
    recordedDiv D d P n=P/ₘ D := by
  have hdeg : (actualDVP D P d n).degree<D.degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact actualDVP_degree D P d n hm hd hp
  exact (div_modByMonic_unique (recordedDiv D d P n) (actualDVP D P d n) hm
    ⟨actual_record_equation D d P n,hdeg⟩).1.symm
#print axioms GammaActualFixedQuotient.actual_record_eval
#print axioms GammaActualFixedQuotient.actual_recorded_divide

theorem actual_cut_quotient_28 (lit : Pair K→K) (h0 : lit ⟨fun _=>0,0⟩=0)
    (D src : ℕ→Expr K) (H P : K[X]) (hH : H.Monic) (d : Nat) (hd : H.natDegree=d)
    (hD : ∀ k,(D k).eval lit=H.coeff k) (hP : ∀ k,(src k).eval lit=P.coeff k) (k : ℕ) :
    (recordedQCoeff D d (actualTake src (d+28)) 28 k).eval lit =
      ((actualCut P (d+28))/ₘ H).coeff k := by
  rw [actual_record_eval lit h0 _ _ _ _ H (actualCut P (d+28)) hD
    (fun j=>actualTake_eval lit h0 _ P hP _ j),actual_recorded_divide _ _ _ _ hH hd (actualCut_deg _ _)]

#print axioms GammaActualFixedQuotient.actual_cut_quotient_28
end GammaActualFixedQuotient
