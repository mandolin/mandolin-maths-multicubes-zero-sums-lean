import D6CleanPortLocality
namespace AtlasD6SupportLocality
open AtlasD6PortLocality D6FormalActualPorts D6LiteralAdjMV Matrix
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A]
lemma padded_local {n:Nat}{S:I→Prop}(a:(I→A)→Fin n→Port I A)(ha:∀k,Local S (fun d=>a d k))(k:Nat):
 Local S (fun d=>padded (List.ofFn (a d)) k) := by
 by_cases hk:k<n
 · have h: (fun d=>padded (List.ofFn (a d)) k)=(fun d=>a d ⟨k,hk⟩) := by
     funext d; simp [padded,List.getElem?_ofFn,hk]
   rw [h];exact ha _
 · have h: (fun d=>padded (List.ofFn (a d)) k)=(fun _=>pConst (I:=I) (0:A)) := by
     funext d; simp [padded,List.getElem?_ofFn,hk]
   rw [h];exact const_local _ _
lemma update_local {S:I→Prop}(n i k:Nat)(D t:(I→A)→Nat→Port I A)(hD:∀k,Local S (fun d=>D d k))(ht:∀k,Local S (fun d=>t d k)):
 Local S (fun d=>updateLow d n i (D d) (t d) k) := by
 by_cases h : i ≤ k ∧ k < i+n
 · simp only [updateLow,h,if_true]
   exact add_local (ht k) (neg_local (mul_local (hD (k-i)) (ht (n+i))))
 · simp only [updateLow,h,if_false];exact ht k
lemma dv_local {S:I→Prop}(n l:Nat)(D t:(I→A)→Nat→Port I A)(hD:∀k,Local S (fun d=>D d k))(ht:∀k,Local S (fun d=>t d k))(k:Nat):
 Local S (fun d=>runDV d n (D d) l (t d) k) := by
 induction l generalizing t k with
 | zero=>exact ht k
 | succ j ih=>
   exact ih (fun d=>updateLow d n j (D d) (t d)) (fun k=>update_local n j k D t hD ht) k
lemma initial_local {S:I→Prop}{s:Nat}(n:Nat)(D:(I→A)→Nat→Port I A)(a:(I→A)→Fin s→Port I A)
 (hD:∀k,Local S (fun d=>D d k))(ha:∀k,Local S (fun d=>a d k))(k:Fin n):
 Local S (fun d=>initialRemainder d n (D d) (List.ofFn (a d)) k) := by
 simp only [initialRemainder,List.length_ofFn]
 exact dv_local n (s-n) D (fun d k=>padded (List.ofFn (a d)) k) hD (padded_local a ha) k.val
lemma advance_local {S:I→Prop}{n:Nat}(D T:(I→A)→Fin (n+1)→Port I A)
 (hD:∀k,Local S (fun d=>D d k))(ht:∀k,Local S (fun d=>T d k))(k:Fin (n+1)):
 Local S (fun d=>advanceCol d (D d) (T d) k) := by
 unfold advanceCol
 by_cases h:k.val=0
 · simp only [h,if_true];exact add_local (const_local _ 0) (neg_local (mul_local (ht _) (hD _)))
 · simp only [h,if_false];exact add_local (ht _) (neg_local (mul_local (ht _) (hD _)))
lemma cols_local {S:I→Prop}{n:Nat}(D T:(I→A)→Fin (n+1)→Port I A)(hD:∀k,Local S (fun d=>D d k))(ht:∀k,Local S (fun d=>T d k))(j:Nat)(k:Fin (n+1)):
 Local S (fun d=>physicalCols d (D d) (T d) j k) := by
 induction j generalizing k with
 | zero=>exact ht k
 | succ j ih=>exact advance_local D (fun d=>physicalCols d (D d) (T d) j) hD ih k
lemma det_local {S:I→Prop}{n:Nat}(M:(I→A)→Matrix (Fin n) (Fin n) (Port I A))(hM:∀r c,Local S (fun d=>M d r c)):
 Local S (fun d=>(adjmvPort d (M d) (fun i=>pConst (if i.val=0 then 1 else 0))).1) := by
 have hb(d:I→A)(i:I)(hi:¬S i):maxMat (M d) i=0 := by
   unfold maxMat
   apply le_antisymm _ (Nat.zero_le _)
   apply Finset.sup_le
   intro x hx
   exact le_of_eq ((hM x.1 x.2).1 d i hi)
 simp_rw [actual_det_literal]
 refine ⟨?_,?_⟩
 · intro d i hi
   simp [matrixPort,hb d i hi]
 · intro d e h
   have hMe:M d=M e := by ext r c;exact (hM r c).2 d e h
   dsimp only
   rw [hMe]
   unfold matrixPort
   congr 1
   congr 1
   ext r c
   exact flat_agree h _ _ (hb e)
theorem support_det_local {S:I→Prop}{s:Nat}(n:Nat)(D:(I→A)→Nat→Port I A)(H:(I→A)→Fin s→Port I A)
 (hD:∀k,Local S (fun d=>D d k))(hH:∀k,Local S (fun d=>H d k)):
 Local S (fun d=>(actualSupportD d n (D d) (List.ofFn (H d))).1) := by
 unfold actualSupportD
 apply det_local
 intro r c
 exact cols_local (fun d i=>D d i.val) (fun d=>initialRemainder d (n+1) (D d) (List.ofFn (H d)))
   (fun k=>hD k.val) (initial_local (n+1) D H hD hH) c.val r
#print axioms support_det_local
end AtlasD6SupportLocality