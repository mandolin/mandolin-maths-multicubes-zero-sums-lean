import D6CleanPrimitiveLocality
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6SupportLocality D6FormalActualPorts D6LiteralAdjMV Matrix
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A]
theorem adjmv_local {S:I→Prop}{n:Nat}(M:(I→A)→Matrix (Fin n) (Fin n) (Port I A))(u:(I→A)→Fin n→Port I A)(hM:∀r c,Local S (fun d=>M d r c))(hu:∀r,Local S (fun d=>u d r))(k:Fin n):
 Local S (fun d=>(adjmvPort d (M d) (u d)).2 k):=by
 have hb(d:I→A)(i:I)(hi:¬S i):maxMat (M d) i=0 := by
   unfold maxMat
   apply le_antisymm _ (Nat.zero_le _)
   apply Finset.sup_le
   intro x hx
   exact le_of_eq ((hM x.1 x.2).1 d i hi)
 have hv(d:I→A)(i:I)(hi:¬S i):maxVec (u d) i=0 := by
   unfold maxVec
   apply le_antisymm _ (Nat.zero_le _)
   apply Finset.sup_le
   intro x hx
   exact le_of_eq ((hu x).1 d i hi)
 refine ⟨?_,?_⟩
 · intro d i hi
   simp [adjmvPort,hb d i hi,hv d i hi]
 · intro d e h
   have hMe:M d=M e := by ext r c;exact (hM r c).2 d e h
   have hue:u d=u e := by funext r; exact (hu r).2 d e h
   dsimp only
   rw [hMe,hue]
   have hflat:(M e).map (fun p=>flat d p (maxMat (M e)))=(M e).map (fun p=>flat e p (maxMat (M e))):=by
     ext r c
     exact flat_agree h _ _ (hb e)
   have hvec:(fun r=>flat d (u e r) (maxVec (u e)))=(fun r=>flat e (u e r) (maxVec (u e))):=by
     funext r
     exact flat_agree h _ _ (hv e)
   unfold adjmvPort
   dsimp only
   rw [hflat,hvec]
theorem support_adj_local {S:I→Prop}{s:Nat}(n:Nat)(D:(I→A)→Nat→Port I A)(H:(I→A)→Fin s→Port I A)
 (hD:∀k,Local S (fun d=>D d k))(hH:∀k,Local S (fun d=>H d k))(k:Fin (n+1)):
 Local S (fun d=>(actualSupportD d n (D d) (List.ofFn (H d))).2 k) := by
 unfold actualSupportD
 apply adjmv_local
 · intro r c
   exact cols_local (fun d i=>D d i.val) (fun d=>initialRemainder d (n+1) (D d) (List.ofFn (H d)))
    (fun k=>hD k.val) (initial_local (n+1) D H hD hH) c.val r
 · intro r
   exact const_local _ _
#print axioms adjmv_local
#print axioms support_adj_local
end AtlasD6SourceCell