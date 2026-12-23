import D6ActualActive
import D6LiteralAdjMV
set_option linter.all false

namespace D6FormalActualPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
def updateLow (d : I→A) (n i : Nat) (D t : Nat→Port I A) (k : Nat) : Port I A :=
  if i≤k ∧ k < i+n then pAdd d (t k) (pNeg (pMul (D (k-i)) (t (n+i)))) else t k
def runDV (d : I→A) (n : Nat) (D : Nat→Port I A) : Nat→(Nat→Port I A)→Nat→Port I A
  | 0,t => t
  | i+1,t => runDV d n D i (updateLow d n i D t)
def numUpdate {K : Type*} [Ring K] (n i : Nat) (D t : Nat→K) (k : Nat) : K :=
  if i≤k ∧ k < i+n then t k-D (k-i)*t (n+i) else t k
def numDV {K : Type*} [Ring K] (n : Nat) (D : Nat→K) : Nat→(Nat→K)→Nat→K
  | 0,t => t
  | i+1,t => numDV n D i (numUpdate n i D t)
def padded (a : List (Port I A)) (k : Nat) : Port I A := (a[k]?).getD (pConst 0)
def initialRemainder (d : I→A) (n : Nat) (D : Nat→Port I A) (a : List (Port I A)) (k : Fin n) : Port I A :=
  runDV d n D (a.length-n) (padded a) k.val
theorem updateLow_value (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0)
    (n i : Nat) (D t : Nat→Port I A) (k : Nat) :
    value φ d (updateLow d n i D t k)=numUpdate n i (value φ d ∘ D) (value φ d ∘ t) k := by
  unfold updateLow numUpdate
  by_cases h:i≤k ∧ k < i+n
  · simp [h,value_add φ d _ _ hd,value_neg,value_mul,sub_eq_add_neg]
  · simp [h]
theorem runDV_values (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0)
    (n : Nat) (D : Nat→Port I A) (count : Nat) (t : Nat→Port I A) :
    value φ d ∘ runDV d n D count t=numDV n (value φ d ∘ D) count (value φ d ∘ t) := by
  induction count generalizing t with
  | zero => rfl
  | succ count ih =>
    rw [runDV,numDV,ih]
    congr 1
    funext k
    exact updateLow_value φ d hd n count D t k
theorem updateLow_literal_den (d : I→A) (n i j : Nat) (D t : Nat→Port I A) (hj : j<n) (k : I) :
  (updateLow d n i D t (i+j)).den k=
    max ((t (i+j)).den k) ((D j).den k+(t (n+i)).den k) := by
  unfold updateLow
  rw [if_pos (by omega),Nat.add_sub_cancel_left]
  rfl
theorem updateLow_saved_top (d : I→A) (n i : Nat) (D t : Nat→Port I A) :
  updateLow d n i D t (n+i)=t (n+i) := by
  unfold updateLow
  exact if_neg (by omega)
#print axioms runDV_values
#print axioms updateLow_literal_den
#print axioms updateLow_saved_top
end D6FormalActualPorts


namespace D6FormalActualPorts
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def pref (t : Nat→K) (n : Nat) : K[X] := ∑ k∈Finset.range n,C (t k)*X^k
theorem pref_coeff (t : Nat→K) (n k : Nat) :
    (pref t n).coeff k=if k < n then t k else 0 := by
  classical
  unfold pref
  rw [finsetSum_coeff]
  by_cases hk : k < n
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp [coeff_C_mul,coeff_X_pow]
    · intro j _ hj
      simp [coeff_C_mul,coeff_X_pow,hj,Ne.symm hj]
    · simp [hk]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have h : k≠j := fun e=>hk (e ▸ Finset.mem_range.mp hj)
    simp [coeff_C_mul,coeff_X_pow,h]
theorem pref_step (n i : Nat) (D t : Nat→K) :
    pref (numUpdate n i D t) (n+i) =
       pref t (n+i+1)-C (t (n+i))*(X^i*(pref D n+X^n)) := by
  ext k
  rw [pref_coeff,coeff_sub,pref_coeff,coeff_C_mul,coeff_X_pow_mul']
  by_cases hk : k < n+i
  · have hks : k < n+i+1 := by omega
    by_cases hi : i≤k
    · have hd : k-i < n := by omega
      have hn : k-i≠n := by omega
      have hn' : n≠k-i := Ne.symm hn
      simp [numUpdate,hk,hks,hi,pref_coeff,coeff_X_pow,hd,hn,hn',show k < i+n by omega,mul_comm]
    · simp [numUpdate,hk,hks,hi]
  · by_cases he : k=n+i
    · subst k
      have hn : n+i-i=n := by omega
      simp [hn,pref_coeff,coeff_X_pow,show i≤n+i by omega,show n+i<n+i+1 by omega]
    · have hd : n+i<k := by omega
      have hi : i≤k := by omega
      have hkn : ¬ k-i < n := by omega
      have hn : n≠k-i := by omega
      simp [hk,hi,pref_coeff,coeff_X_pow,hkn,hn,Ne.symm hn,show ¬ k < n+i+1 by omega]
#print axioms pref_step
end D6FormalActualPorts


namespace D6FormalActualPorts
open Polynomial AdjoinRoot
variable {K : Type*} [CommRing K] [Nontrivial K]
theorem pref_degree (t : Nat→K) (n : Nat) : (pref t n).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  simp [pref_coeff,not_lt_of_ge hk]
theorem initial_numDV_is_rem (n : Nat) (D : K[X]) (t : Nat→K) (count : Nat)
    (hD : D.Monic) (hdeg : D.degree=n) (hDe : D=pref D.coeff n+X^n) :
    pref (numDV n D.coeff count t) n=(pref t (n+count)) %ₘ D := by
  induction count generalizing t with
  | zero =>
    change pref t n=(pref t n)%ₘ D
    exact ((modByMonic_eq_self_iff hD).2 (hdeg ▸ pref_degree t n)).symm
  | succ i ih =>
    rw [numDV,ih,pref_step,←hDe]
    apply GammaActualActiveFloor.remEqual D _ _ hD
    rw [map_sub,map_mul,map_mul,mk_self,mul_zero,mul_zero,sub_zero]
    simp only [Nat.add_assoc]
#print axioms initial_numDV_is_rem
end D6FormalActualPorts

namespace D6FormalActualPorts
open Polynomial
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
theorem initial_physical_dv (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0)
    (n : Nat) (P D : K[X]) (a : List (Port I A)) (b : Nat→Port I A)
    (hD : D.Monic) (hdeg : D.degree=n) (hDe : D=pref D.coeff n+X^n)
    (hb : ∀ k,value φ d (b k)=D.coeff k)
    (ha : pref (value φ d ∘ padded a) (n+(a.length-n))=P) (k : Fin n) :
    value φ d (initialRemainder d n b a k)=(P%ₘD).coeff k.val := by
  unfold initialRemainder
  have H := congrFun (runDV_values φ d hd n b (a.length-n) (padded a)) k.val
  change value φ d (runDV d n b (a.length-n) (padded a) k.val)=_ at H
  rw [H,show value φ d ∘ b = D.coeff by funext k; exact hb k]
  have E := congrArg (fun p:K[X]=>p.coeff k.val)
    (initial_numDV_is_rem n D (value φ d ∘ padded a) (a.length-n) hD hdeg hDe)
  simpa only [pref_coeff,if_pos k.isLt,ha] using E
#print axioms initial_physical_dv
end D6FormalActualPorts

namespace D6FormalActualPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
def advanceCol (d : I→A) {n : Nat} (D prev : Fin (n+1)→Port I A) (i : Fin (n+1)) : Port I A :=
  let v := if i.val=0 then pConst 0 else prev ⟨i.val-1,by omega⟩
  pAdd d v (pNeg (pMul (prev (Fin.last n)) (D i)))
def physicalCols (d : I→A) {n : Nat} (D Hrem : Fin (n+1)→Port I A) : Nat→Fin (n+1)→Port I A
  | 0 => Hrem
  | j+1 => advanceCol d D (physicalCols d D Hrem j)
theorem advanceCol_values (φ : A→+*K) (d : I→A) (hd : ∀ i, φ (d i)≠0)
    {n : Nat} (D prev : Fin (n+1)→Port I A) (i : Fin (n+1)) :
  value φ d (advanceCol d D prev i) =
    (if i.val=0 then 0 else value φ d (prev ⟨i.val-1,by omega⟩))-
      value φ d (prev (Fin.last n))*value φ d (D i) := by
  unfold advanceCol
  simp only [value_add φ d _ _ hd,value_neg,value_mul,sub_eq_add_neg]
  split <;> simp_all [value_const]
theorem advanceCol_literal_den (d : I→A) {n : Nat} (D prev : Fin (n+1)→Port I A)
    (i : Fin (n+1)) (k : I) :
  (advanceCol d D prev i).den k =
    max (if i.val=0 then 0 else (prev ⟨i.val-1,by omega⟩).den k)
      ((prev (Fin.last n)).den k+(D i).den k) := by
  unfold advanceCol pAdd pNeg pMul
  split <;> rfl
#print axioms advanceCol_values
#print axioms advanceCol_literal_den
end D6FormalActualPorts

namespace D6FormalActualPorts
open Polynomial AdjoinRoot
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
theorem deg_truncate_self (P : K[X]) (n : Nat) (h : P.degree<n) :
    pref P.coeff n=P := by
  ext k
  rw [pref_coeff]
  split
  · rfl
  · symm
    apply coeff_eq_zero_of_degree_lt
    exact h.trans_le (by exact_mod_cast Nat.le_of_not_gt ‹¬ k < n›)
theorem xor_rem_cast (D P : K[X]) (hD : D.Monic) :
    (X*(P%ₘ D))%ₘ D=(P*X)%ₘ D := by
  apply GammaActualActiveFloor.remEqual D _ _ hD
  rw [map_mul,GammaActualActiveFloor.remMk D _ hD,map_mul,mul_comm]
theorem advance_actual_rem (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0)
    (n : Nat) (P D : K[X]) (hD : D.Monic) (hdeg : D.degree=n+1)
    (hDe : D=pref D.coeff (n+1)+X^(n+1))
    (Db prev : Fin (n+1)→Port I A)
    (hDb : ∀k,value φ d (Db k)=D.coeff k.val)
    (hp : ∀k,value φ d (prev k)=(P%ₘ D).coeff k.val) (k : Fin (n+1)) :
    value φ d (advanceCol d Db prev k)=((P*X)%ₘ D).coeff k.val := by
  let R := P%ₘ D
  let t := (X*R).coeff
  have hR : R.degree < n+1 := hdeg ▸ degree_modByMonic_lt P hD
  have hT : (X*R).degree < ↑(n+2) := by
    rw [degree_lt_iff_coeff_zero]
    intro a ha
    have h1 : a-1+1=a := by omega
    conv_lhs => rw [←h1,coeff_X_mul]
    apply coeff_eq_zero_of_degree_lt
    exact hR.trans_le (by exact_mod_cast (show n+1≤a-1 by omega))
  have hP : pref t (n+1+1)=X*R := deg_truncate_self _ _ (by simpa [Nat.add_assoc] using hT)
  have hrem := initial_numDV_is_rem (n+1) D t 1 hD hdeg hDe
  rw [hP,xor_rem_cast D P hD] at hrem
  have E := congrArg (fun p:K[X]=>p.coeff k.val) hrem
  simp only [pref_coeff,if_pos k.isLt,numDV,numUpdate,Nat.zero_le,true_and,Nat.zero_add,Nat.sub_zero] at E
  simp only [Nat.add_zero] at E
  rw [advanceCol_values φ d hd,hDb,hp]
  have ht0 : t (n+1)=R.coeff n := coeff_X_mul R n
  rw [ht0] at E
  have hs : t k.val=(if k.val=0 then 0 else R.coeff (k.val-1)) := by
    by_cases hk : k.val=0
    · simp [t,hk,coeff_X_mul_zero]
    · have h : k.val-1+1=k.val := by omega
      rw [if_neg hk]
      change (X*R).coeff k.val = _
      conv_lhs => rw [←h,coeff_X_mul]
  rw [hs] at E
  simpa only [hp,Fin.val_last,R,mul_comm] using E
#print axioms advance_actual_rem
end D6FormalActualPorts

namespace D6FormalActualPorts
open Polynomial
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
theorem actual_all_physical_cols (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0)
    (n : Nat) (P D : K[X]) (hD : D.Monic) (hdeg : D.degree=n+1)
    (hDe : D=pref D.coeff (n+1)+X^(n+1))
    (Db : Fin (n+1)→Port I A) (b : Nat→Port I A) (input : List (Port I A))
    (hDb : ∀k,value φ d (Db k)=D.coeff k.val)
    (hb : ∀k,value φ d (b k)=D.coeff k)
    (hi : pref (value φ d ∘ padded input) (n+1+(input.length-(n+1)))=P)
    (j : Nat) (k : Fin (n+1)) :
    value φ d (physicalCols d Db (initialRemainder d (n+1) b input) j k)=
      ((P*X^j)%ₘD).coeff k.val := by
  induction j generalizing k with
  | zero => simpa [physicalCols] using initial_physical_dv φ d hd (n+1) P D input b hD hdeg hDe hb hi k
  | succ j ih =>
    simpa only [physicalCols,pow_succ,mul_assoc] using
      advance_actual_rem φ d hd n (P*X^j) D hD hdeg hDe Db
        (physicalCols d Db (initialRemainder d (n+1) b input) j) hDb ih k
#print axioms actual_all_physical_cols
end D6FormalActualPorts

namespace D6LiteralAdjMV
open Polynomial Matrix D6FormalActualPorts
variable {A I K : Type*} [CommRing A] [Nontrivial A] [Field K] [Fintype I]
def actualColsMatrix (d : I→A) (n : Nat) (b : Nat→Port I A) (input : List (Port I A)) :
    Matrix (Fin (n+1)) (Fin (n+1)) (Port I A) :=
  fun k j=>physicalCols d (fun i=>b i.val) (initialRemainder d (n+1) b input) j.val k
noncomputable def actualSupportD (d : I→A) (n : Nat) (b : Nat→Port I A) (input : List (Port I A)) :=
  adjmvPort d (actualColsMatrix d n b input) (fun i=>pConst (if i.val=0 then 1 else 0))
theorem actual_support_ports (φ : A→+*K) (d : I→A) (hd : ∀ i,φ (d i)≠0)
    (n : Nat) (P D : K[X]) (hD : D.Monic) (hdeg : D.degree=n+1)
    (hDe : D=pref D.coeff (n+1)+X^(n+1)) (b : Nat→Port I A) (input : List (Port I A))
    (hb : ∀k,value φ d (b k)=D.coeff k)
    (ht : pref (value φ d ∘ padded input) (n+1+(input.length-(n+1)))=P) :
    let S : Matrix (Fin (n+1)) (Fin (n+1)) K := fun k j=>((P*X^j.val)%ₘ D).coeff k.val
    let x := actualSupportD d n b input
    value φ d x.1=S.det ∧ ∀i,
      value φ d (x.2 i)=(S.adjugate *ᵥ (fun k=>if k.val=0 then 1 else 0)) i := by
  dsimp only
  let M:=actualColsMatrix d n b input
  let S : Matrix (Fin (n+1)) (Fin (n+1)) K := fun k j=>((P*X^j.val)%ₘ D).coeff k.val
  let e : Fin (n+1)→Port I A:=fun i=>pConst (if i.val=0 then 1 else 0)
  have hM : M.map (value φ d)=S := by
    ext r c
    exact actual_all_physical_cols φ d hd n P D hD hdeg hDe (fun i=>b i.val) b input
      (fun k=>hb k.val) hb ht c.val r
  have hE : value φ d ∘e=(fun i=>if i.val=0 then 1 else 0) := by
    funext i
    simp only [Function.comp_apply,e,value_const]
    split <;> simp
  change value φ d (adjmvPort d M e).1=S.det ∧ ∀i,
    value φ d ((adjmvPort d M e).2 i)=(S.adjugate *ᵥ (fun k=>if k.val=0 then 1 else 0)) i
  constructor
  · rw [actual_det_literal,actual_det_port_formal φ d M _ (maxMat_ge M) hd,hM]
  · intro i
    rw [actual_adjugate_value φ d hd (by omega),hM,hE]
#print axioms actual_support_ports
end D6LiteralAdjMV


namespace D6LiteralAdjMV
open Polynomial Matrix D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
def tag1SupportDegree (j : Fin 4) : Nat := if j.val < 2 then 2 else 5
noncomputable def tag1SupportEval (d raw : Fin 364→A)
    (b : Fin 4→Nat→Port (Fin 364) A) (input : Fin 4→List (Port (Fin 364) A)) (j : Fin 4) :
    Port (Fin 364) A × Port (Fin 364) A :=
  let C := actualSupportD d (tag1SupportDegree j) (b j) (input j)
  actualSupportInv d raw j C.1
theorem actual_tag1_same_support (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (b : Fin 4→Nat→Port (Fin 364) A) (input : Fin 4→List (Port (Fin 364) A))
    (q : A) (j : Fin 4) (H D : K[X])
    (hD : D.Monic) (hdeg : D.degree=tag1SupportDegree j+1)
    (hDe : D=pref D.coeff (tag1SupportDegree j+1)+X^(tag1SupportDegree j+1))
    (hb : ∀k,value φ d (b j k)=D.coeff k)
    (ht : pref (value φ d ∘ padded (input j)) (tag1SupportDegree j+1+((input j).length-(tag1SupportDegree j+1)))=H)
    (hr : d (supportRead j)=raw (supportRead j)*(actualSupportD d (tag1SupportDegree j) (b j) (input j)).1.num+raw (supportReadNext j)*q) :
    let S : Matrix (Fin (tag1SupportDegree j+1)) (Fin (tag1SupportDegree j+1)) K :=
      fun k l=>((H*X^l.val)%ₘ D).coeff k.val
    let p := tag1SupportEval d raw b input j
    value φ d p.1*S.det=1+φ q*value φ d p.2 := by
  dsimp only [tag1SupportEval]
  rw [←(actual_support_ports φ d hd _ H D hD hdeg hDe _ _ hb ht).1]
  exact physical_session_inverse φ d hd _ _ q _ _ hr
#print axioms actual_tag1_same_support
end D6LiteralAdjMV

namespace D6LiteralAdjMV
open Polynomial Matrix D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
theorem actual_tag1_projection_same228 (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (b : Nat→Port (Fin 364) A) (input : List (Port (Fin 364) A))
    (q : A) (R D : K[X])
    (hD : D.Monic) (hdeg : D.degree=9)
    (hDe : D=pref D.coeff 9+X^9)
    (hb : ∀k,value φ d (b k)=D.coeff k)
    (ht : pref (value φ d ∘ padded input) (9+(input.length-9))=R)
    (hr : d 228=raw 228*(actualSupportD d 8 b input).1.num+raw 229*q) :
    let S : Matrix (Fin 9) (Fin 9) K := fun k l=>((R*X^l.val)%ₘ D).coeff k.val
    let x := (actualSupportD d 8 b input).1
    let p := physInv d 228 x (raw 228) (raw 229)
    value φ d p.1*S.det=1+φ q*value φ d p.2 := by
  dsimp only
  rw [←(actual_support_ports φ d hd 8 R D hD hdeg hDe b input hb ht).1]
  exact physical_session_inverse φ d hd _ _ q _ _ hr
#print axioms actual_tag1_projection_same228
end D6LiteralAdjMV
