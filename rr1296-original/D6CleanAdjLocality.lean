import D6CleanActualLateSimpleRoots
import D6CleanFoldHLocality
namespace AtlasD6AdjLocality
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality D6FormalActualPorts D6LiteralAdjMV Matrix
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A]
theorem adj_local {S:I→Prop}{n:Nat}(M:(I→A)→Matrix (Fin n) (Fin n) (Port I A))(u:(I→A)→Fin n→Port I A)
 (hM:∀r c,Local S (fun d=>M d r c))(hu:∀i,Local S (fun d=>u d i))(i:Fin n):
 Local S (fun d=>(adjmvPort d (M d) (u d)).2 i) := by
 have hb(d:I→A)(i:I)(hi:¬S i):maxMat (M d) i=0 := by
   unfold maxMat
   apply le_antisymm _ (Nat.zero_le _)
   apply Finset.sup_le;intro x hx
   exact le_of_eq ((hM x.1 x.2).1 d i hi)
 have hc(d:I→A)(i:I)(hi:¬S i):maxVec (u d) i=0 := by
   unfold maxVec
   apply le_antisymm _ (Nat.zero_le _)
   apply Finset.sup_le;intro x hx
   exact le_of_eq ((hu x).1 d i hi)
 refine ⟨?_,?_⟩
 · intro d k hk
   simp [adjmvPort,hb d k hk,hc d k hk]
 · intro d e h
   dsimp only
   have he:M d=M e:=by ext r c;exact (hM r c).2 d e h
   have hue:u d=u e:=funext (fun i=>(hu i).2 d e h)
   rw [he,hue]
   have hB:(M e).map (fun p=>flat d p (maxMat (M e)))=(M e).map (fun p=>flat e p (maxMat (M e))) := by
     ext r c;exact flat_agree h _ _ (hb e)
   have hy:(fun r=>flat d (u e r) (maxVec (u e)))=(fun r=>flat e (u e r) (maxVec (u e))) := funext (fun r=>flat_agree h _ _ (hc e))
   unfold adjmvPort
   dsimp only
   rw [hB,hy]
#print axioms adj_local
end AtlasD6AdjLocality