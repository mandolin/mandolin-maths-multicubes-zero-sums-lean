import D6CleanFirstSupportRoot
namespace AtlasD6FoldHLocality
open AtlasD6PortLocality D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
variable {I A:Type*}[Fintype I][CommRing A]
lemma fold_map_local {S:I→Prop}{α:Type*}(l:List α)(f:α→(I→A)→Port I A)(hf:∀x,Local S (f x))
 (a:(I→A)→Port I A)(ha:Local S a):
 Local S (fun d=>(l.map (fun x=>f x d)).foldl (pAdd d) (a d)) := by
 induction l generalizing a with
 | nil=>exact ha
 | cons x xs ih=>exact ih (fun d=>pAdd d (a d) (f x d)) (add_local ha (hf x))
lemma mulTape_local {S:I→Prop}{n m:Nat}(a:(I→A)→Fin n→Port I A)(b:(I→A)→Fin m→Port I A)
 (ha:∀i,Local S (fun d=>a d i))(hb:∀j,Local S (fun d=>b d j))(k:Nat):
 Local S (fun d=>mulTape d (a d) (b d) k) := by
 let L:List (Fin n×Fin m):=(List.ofFn (fun i:Fin n=>List.ofFn (fun j:Fin m=>(i,j)))).flatten
 let f:Fin n×Fin m→(I→A)→Port I A:=fun ij d=>if ij.1.val+ij.2.val=k then pMul (a d ij.1) (b d ij.2) else pConst 0
 have hf:∀ij,Local S (f ij):=by
   intro ij;unfold f
   by_cases h:ij.1.val+ij.2.val=k
   · simp only [h,if_true];exact mul_local (ha _) (hb _)
   · simp only [h,if_false];exact const_local S 0
 have he:(fun d=>mulTape d (a d) (b d) k)=(fun d=>(L.map (fun ij=>f ij d)).foldl (pAdd d) (pConst 0)):=by
   funext d
   simp [mulTape,terms,L,List.map_flatten,List.map_ofFn,f,Function.comp_def]
 rw [he]
 exact fold_map_local L f hf (fun _=>pConst 0) (const_local S 0)
theorem removeH_local {A:Type*}[CommRing A][Nontrivial A]{S:Fin 364→Prop}{h n:Nat}
 (H:(Fin 364→A)→Fin h→Port (Fin 364) A)(D:(Fin 364→A)→Fin (n+1)→Port (Fin 364) A)
 (hH:∀i,Local S (fun d=>H d i))(hD:∀j,Local S (fun d=>D d j))(k:Fin (h+(n+1)-1)):
 Local S (fun d=>removeH d (H d) (D d) k) :=
 mulTape_local H D hH hD k.val
#print axioms removeH_local
end AtlasD6FoldHLocality