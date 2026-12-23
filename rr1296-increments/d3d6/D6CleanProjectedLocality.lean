import D6CleanBasisLocality
namespace AtlasD6ProjectedLocality
open AtlasD6PortLocality AtlasD6BasisLocality AtlasD6FoldHLocality AtlasD6SupportLocality D6FormalActualPorts D6LiteralTapes D6Tag1PhysicalVmat D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6ActualVmat
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma shifted_local {S:Fin 364→Prop}{n:Nat}(a:Nat)(z:(Fin 364→A)→Fin n→PT)(hz:∀k,Local S (fun d=>z d k))(k:Fin (a+n)):
 Local S (fun d=>shiftedTape a (z d) k) := by
 unfold shiftedTape
 split
 · exact const_local S 0
 · exact hz _
lemma mt_local {S:Fin 364→Prop}{n:Nat}(z:(Fin 364→A)→Fin n→PT)(hz:∀k,Local S (fun d=>z d k))(k:Fin (n+n-1)):
 Local S (fun d=>mt d (z d) (z d) k) :=
 mulTape_local z z hz hz k.val
lemma mono_local {S:Fin 364→Prop}{n:Nat}(D:(Fin 364→A)→Fin (n+1)→PT)(z:(Fin 364→A)→Fin n→PT)
 (hD:∀k,Local S (fun d=>D d k))(hz:∀k,Local S (fun d=>z d k))(a:Nat)(b:Fin 3)(k:Fin n):
 Local S (fun d=>monoTape d (D d) (z d) a b k) := by
 let dT:=fun d=>padded (List.ofFn (D d))
 have hdT:∀j,Local S (fun d=>dT d j):=padded_local D hD
 fin_cases b
 · exact initial_local n dT (fun d=>shiftedTape a (fun _:Fin 1=>pConst 1)) hdT
      (shifted_local a (fun _ _=>pConst 1) (fun _=>const_local S 1)) k
 · exact initial_local n dT (fun d=>shiftedTape a (z d)) hdT (shifted_local a z hz) k
 · let zz:=fun d=>initialRemainder d n (dT d) (List.ofFn (mt d (z d) (z d)))
   have hzz:∀i,Local S (fun d=>zz d i):=initial_local n dT (fun d=>mt d (z d) (z d)) hdT (mt_local z hz)
   exact initial_local n dT (fun d=>shiftedTape a (zz d)) hdT (shifted_local a zz hzz) k
lemma physicalVmat_local {S:Fin 364→Prop}
 (D:(Fin 364→A)→(j:Fin 4)→Fin (width j+1)→PT)
 (z:(Fin 364→A)→(j:Fin 4)→Fin (width j)→PT)
 (hD:∀j k,Local S (fun d=>D d j k))(hz:∀j k,Local S (fun d=>z d j k))(i:Fin 18)(k:Fin 30):
 Local S (fun d=>physicalVmat d (D d) (z d) i k) := by
 unfold physicalVmat
 exact mono_local _ _ (hD _) (hz _) _ _ _
#print axioms physicalVmat_local
end AtlasD6ProjectedLocality