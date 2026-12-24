import RR1296D4B2AuditPLUHighData
namespace RR1296D4B2AuditPLUHighShape
open RR1296D4B2AuditPLUHighData RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditPLUActualStep RR1296D4B2AuditPLUPlanCertificate RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUPlanIndices
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
lemma p_left : ∀ r:Fin f,oF 0 (pF r)=r:=by decide +kernel
lemma p_right : ∀ r:Fin f,pF (oF 0 r)=r:=by decide +kernel
def perm:Equiv.Perm (Fin f):=⟨pF,oF 0,p_left,p_right⟩
lemma colB:∀t:Fin f,Jn t.val<n:=by decide +kernel
lemma colI:∀a b:Fin f,Fin.val a < Fin.val b→Jn a.val<Jn b.val:=by decide +kernel
lemma rowB:∀t:Fin f,t.val≤Kn t.val∧Kn t.val<f:=by decide +kernel
lemma selectF:∀t:Fin f,oF t.val (kF t)=t:=by decide +kernel
lemma nextF:∀t r:Fin f,oF (t.val+1) r=oF t.val ((Equiv.swap t (kF t)) r):=by decide +kernel
lemma firstF:∀t r:Fin f,Fin.val t ≤ Fin.val r → Fin.val r < Kn t.val → (Lf (oF t.val r).val t.val).plus=0:=by decide +kernel
lemma unitF:∀t:Fin f,allUnits (Uf t.val (Jn t.val))=true:=by decide +kernel
lemma belowF:∀t a:Fin f,Fin.val t < Fin.val a→Uf a.val (Jn t.val)=zeroF:=by decide +kernel
lemma diagF:∀r:Fin f,Lf r.val r.val=oneF:=by decide +kernel
lemma lowF:∀r a:Fin f,Fin.val r < Fin.val a→Lf r.val a.val=zeroF:=by decide +kernel
lemma skipEmpty:∀t:Fin f,t.val≠39→nextCol Jn t.val=Jn t.val:=by decide +kernel
lemma skip39:∀c:Fin n,nextCol Jn 39≤c.val→c.val<Jn 39→∀a:Fin f,39≤a.val→(Uf a.val c.val).plus=0:=by decide +kernel
lemma skipF:∀t:Fin f,∀c:Fin n,nextCol Jn t.val≤c.val→c.val<Jn t.val→∀a:Fin f,t.val≤a.val→(Uf a.val c.val).plus=0:=by
 intro t c hl hh a ha
 by_cases h:t.val=39
 · rw [h] at hl hh ha
   exact skip39 c hl hh a ha
 · rw [skipEmpty t h] at hl
   omega
lemma hLower:LowerUnit Lf f:=by
 refine ⟨?_,?_⟩
 · intro r hr;exact diagF ⟨r,hr⟩
 · intro r a hr hra ha;exact lowF ⟨r,hr⟩ ⟨a,ha⟩ hra
lemma conditions:PlanConditions Lf Uf Jn Kn oF n:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro t ht;exact colB ⟨t,ht⟩
 · intro a b ha hb;exact colI ⟨a,by omega⟩ ⟨b,hb⟩ ha
 · intro t ht;exact rowB ⟨t,ht⟩
 · intro t ht
   have H:=selectF ⟨t,ht⟩
   have E:kF ⟨t,ht⟩=⟨Kn t,(rowB ⟨t,ht⟩).2⟩:=Fin.ext (Nat.mod_eq_of_lt (rowB ⟨t,ht⟩).2)
   rw [E] at H;exact H
 · intro t ht;funext r
   have H:=nextF ⟨t,ht⟩ r
   have E:kF ⟨t,ht⟩=⟨Kn t,(rowB ⟨t,ht⟩).2⟩:=Fin.ext (Nat.mod_eq_of_lt (rowB ⟨t,ht⟩).2)
   rw [E] at H;exact H
 · intro t ht r hr hk
   exact firstF ⟨t,ht⟩ r hr hk
 · intro t ht;exact unitF ⟨t,ht⟩
 · intro t a hta ha;exact belowF ⟨t,by omega⟩ ⟨a,ha⟩ hta
 · intro t ht c hcl hcu a hat haf;exact skipF ⟨t,ht⟩ ⟨c,by have H:Jn t<n:=colB ⟨t,ht⟩;exact lt_trans hcu H⟩ hcl hcu ⟨a,haf⟩ hat
lemma high_plan:PLUPlan Lf Uf (oF 0) (oF f) (pivotCols n hn Jn f) (doneCols n hn (nextCol Jn f)):=
 certificate_plan Lf Uf Jn Kn oF hn conditions f (le_refl _)
#print axioms high_plan
#print axioms hLower
end RR1296D4B2AuditPLUHighShape


