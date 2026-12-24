import RR1296D4B2AuditPLURadixData
namespace RR1296D4B2AuditPLURadixSplit
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLUPlanIndices
set_option maxHeartbeats 1000000
def keep:Array Nat:=#[36,37,38,39,40,41,42,43,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62]
def all:Array Nat:=J++keep
def pc (r:Fin n):Fin n:=⟨all[r.val]!%n,Nat.mod_lt _ hn⟩
def ic (c:Fin n):Fin n:=⟨all.toList.findIdx (fun x=>x==c.val)%n,Nat.mod_lt _ hn⟩
lemma il:∀r:Fin n,ic (pc r)=r:=by decide +kernel
lemma ir:∀r:Fin n,pc (ic r)=r:=by decide +kernel
def cp:Equiv.Perm (Fin n):=⟨pc,ic,il,ir⟩
def splitCols:Fin f⊕Fin 24≃Fin n:=finSumFinEquiv.trans ((finCongr (by decide : f+24=n)).trans cp)
lemma split_left:∀k:Fin f,splitCols (.inl k)=colAt n hn (Jn k.val):=by decide +kernel
lemma split_right:∀k:Fin 24,(splitCols (.inr k)).val=keep[k.val]!:=by decide +kernel
lemma split_actual_piv (k:Fin f):splitCols (.inl k)=(pivotCols n hn Jn f)[k.val]'(by simp):=by
 rw [split_left k]
 simp [pivotCols]
#print axioms split_left
#print axioms split_right
#print axioms split_actual_piv
end RR1296D4B2AuditPLURadixSplit


