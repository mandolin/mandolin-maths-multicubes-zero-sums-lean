import RR1296D4B2AuditPLUPlanCertificate
import RR1296D4B2AuditPLUActualStep
namespace RR1296D4B2AuditFinitePlanInterface
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditPLUPlanCertificate RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUActualStep RR1296D4B2AuditPLUPlanIndices
variable {f n:Nat}
def kFin (hf:0<f)(K:Nat→Nat)(t:Fin f):Fin f:=⟨K t.val%f,Nat.mod_lt _ hf⟩
def FinitePlanChecks (hf:0<f)(L U:Nat→Nat→Four)(J K:Nat→Nat)(O:Nat→Fin f→Fin f)(n:Nat):Prop:=
 (∀t:Fin f,J t.val<n) ∧
 (∀a b:Fin f,a.val<b.val→J a.val<J b.val) ∧
 (∀t:Fin f,t.val≤K t.val∧K t.val<f) ∧
 (∀t:Fin f,O t.val (kFin hf K t)=t) ∧
 (∀t r:Fin f,O (t.val+1) r=O t.val ((Equiv.swap t (kFin hf K t)) r)) ∧
 (∀t r:Fin f,Fin.val t ≤ Fin.val r → Fin.val r < K t.val → (L (O t.val r).val t.val).plus=0) ∧
 (∀t:Fin f,allUnits (U t.val (J t.val))=true) ∧
 (∀t a:Fin f,t.val<a.val→U a.val (J t.val)=zeroF) ∧
 (∀t:Fin f,∀c:Fin n,nextCol J t.val≤c.val→c.val<J t.val→∀a:Fin f,t.val≤a.val→(U a.val c.val).plus=0)
instance finitePlanDecidable (hf:0<f)(L U:Nat→Nat→Four)(J K:Nat→Nat)(O:Nat→Fin f→Fin f)(n:Nat):
 Decidable (FinitePlanChecks hf L U J K O n):=by unfold FinitePlanChecks;infer_instance
theorem finite_conditions (hf:0<f)(L U:Nat→Nat→Four)(J K:Nat→Nat)(O:Nat→Fin f→Fin f)
 (h:FinitePlanChecks hf L U J K O n):PlanConditions L U J K O n:=by
 rcases h with ⟨colB,colI,rowB,selectF,nextF,firstF,unitF,belowF,skipF⟩
 refine ⟨?_,?_ ,?_,?_,?_,?_,?_,?_,?_⟩
 · intro t ht;exact colB ⟨t,ht⟩
 · intro a b ha hb;exact colI ⟨a,by omega⟩ ⟨b,hb⟩ ha
 · intro t ht;exact rowB ⟨t,ht⟩
 · intro t ht
   have H:=selectF ⟨t,ht⟩
   have E:kFin hf K ⟨t,ht⟩=⟨K t,(rowB ⟨t,ht⟩).2⟩:=Fin.ext (Nat.mod_eq_of_lt (rowB ⟨t,ht⟩).2)
   rw [E] at H;exact H
 · intro t ht;funext r
   have H:=nextF ⟨t,ht⟩ r
   have E:kFin hf K ⟨t,ht⟩=⟨K t,(rowB ⟨t,ht⟩).2⟩:=Fin.ext (Nat.mod_eq_of_lt (rowB ⟨t,ht⟩).2)
   rw [E] at H;exact H
 · intro t ht r hr hk;exact firstF ⟨t,ht⟩ r hr hk
 · intro t ht;exact unitF ⟨t,ht⟩
 · intro t a hta ha;exact belowF ⟨t,by omega⟩ ⟨a,ha⟩ hta
 · intro t ht c hcl hcu a hat haf
   exact skipF ⟨t,ht⟩ ⟨c,lt_trans hcu (show J t<n from colB ⟨t,ht⟩)⟩ hcl hcu ⟨a,haf⟩ hat
theorem finite_plan (hf:0<f)(hn:0<n)(L U:Nat→Nat→Four)(J K:Nat→Nat)(O:Nat→Fin f→Fin f)
 (h:FinitePlanChecks hf L U J K O n):
 PLUPlan L U (O 0) (O f) (pivotCols n hn J f) (doneCols n hn (nextCol J f)):=
 certificate_plan L U J K O hn (finite_conditions hf L U J K O h) f (le_refl _)
def FiniteLowerChecks (L:Nat→Nat→Four)(f:Nat):Prop:=
 (∀r:Fin f,L r.val r.val=oneF)∧(∀r a:Fin f,r.val<a.val→L r.val a.val=zeroF)
instance finiteLowerDecidable (L:Nat→Nat→Four)(f:Nat):Decidable (FiniteLowerChecks L f):=by unfold FiniteLowerChecks;infer_instance
lemma finite_lower (L:Nat→Nat→Four)(h:FiniteLowerChecks L f):LowerUnit L f:=by
 refine ⟨?_,?_⟩
 · intro r hr;exact h.1 ⟨r,hr⟩
 · intro r a hr hra ha;exact h.2 ⟨r,hr⟩ ⟨a,ha⟩ hra
#print axioms finite_conditions
#print axioms finite_plan
#print axioms finite_lower
end RR1296D4B2AuditFinitePlanInterface

