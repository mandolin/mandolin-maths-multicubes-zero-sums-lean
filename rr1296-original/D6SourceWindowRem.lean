import D6SourceHighFix
set_option linter.all false
namespace AtlasD6SourceExactAudit
open D6FormalActualPorts D6Tag1ActualUpperPorts
variable {I A:Type*}[Fintype I][CommRing A]
def sourceWindowStep (d:I→A)(D p:Nat→Port I A)(b n i:Nat):Port I A:=
 if n ≤ i ∧ i < b+n then pSub d (p i) (pMul (p (b+n)) (D (i-n))) else p i
def sourceWindowRem (d:I→A)(D:Nat→Port I A)(b:Nat)(p:Nat→Port I A):Nat→Nat→Port I A
 | 0=>p
 | n+1=>sourceWindowRem d D b (sourceWindowStep d D p b n) n
lemma step_prefix_eq (d:I→A)(D p z:Nat→Port I A)(b n:Nat)
 (h:∀ i,i < b+n+1→p i=z i)(i:Nat)(hi:i < b+n):
 pMonicStep d D p b n i=sourceWindowStep d D z b n i:=by
 by_cases hn:n ≤ i
 · simp only [pMonicStep,sourceWindowStep,hn,hi,and_self,if_true]
   rw [h i (by omega),h (b+n) (by omega)]
 · simp only [pMonicStep,sourceWindowStep,hn,false_and,if_false]
   exact h i (by omega)
theorem rem_source_exact_prefix (d:I→A)(D p z:Nat→Port I A)(b n:Nat)
 (h:∀ i,i < b+n→p i=z i)(k:Nat)(hk:k < b):
 pMonicRem d D b p n k=sourceWindowRem d D b z n k:=by
 induction n generalizing p z with
 | zero=>exact h k (by omega)
 | succ n ih=>
   rw [pMonicRem,sourceWindowRem]
   apply ih
   intro i hi
   exact step_prefix_eq d D p z b n (by simpa [Nat.add_assoc] using h) i hi
theorem rem_source_exact_low (d:I→A)(D p:Nat→Port I A)(b n k:Nat)(hk:k < b):
 pMonicRem d D b p n k=sourceWindowRem d D b p n k:=
 rem_source_exact_prefix d D p p b n (by intros;rfl) k hk
#print axioms rem_source_exact_low
end AtlasD6SourceExactAudit