import RR1296D4B2AuditPLURadixOnlyData
namespace RR1296D4B2AuditPLURadixOnlyShape
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditPLUActualStep RR1296D4B2AuditPLUPlanCertificate RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUPlanIndices
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
lemma p_left : ∀ r:Fin f,oF 0 (pF r)=r:=by decide +kernel
lemma p_right : ∀ r:Fin f,pF (oF 0 r)=r:=by decide +kernel
def perm:Equiv.Perm (Fin f):=⟨pF,oF 0,p_left,p_right⟩
lemma colB:∀t:Fin f,Jn t.val<n:=by decide +kernel
lemma colI:∀a b:Fin f,a.val<b.val→Jn a.val<Jn b.val:=by decide +kernel
lemma rowB:∀t:Fin f,t.val≤Kn t.val∧Kn t.val<f:=by decide +kernel
lemma selectF:∀t:Fin f,oF t.val (kF t)=t:=by decide +kernel
lemma nextF:∀t r:Fin f,oF (t.val+1) r=oF t.val ((Equiv.swap t (kF t)) r):=by decide +kernel
lemma firstF:∀t r:Fin f,Fin.val t ≤ Fin.val r → Fin.val r < Kn t.val → (PL (oF t.val r).val t.val).plus=0:=by decide +kernel
lemma unitF:∀t:Fin f,allUnits (PU t.val (Jn t.val))=true:=by decide +kernel
lemma belowF:∀t a:Fin f,t.val<a.val→PU a.val (Jn t.val)=zeroF:=by decide +kernel
lemma diagF:∀r:Fin f,PL r.val r.val=oneF:=by decide +kernel
lemma lowF:∀r a:Fin f,r.val<a.val→PL r.val a.val=zeroF:=by decide +kernel
lemma skip0:∀c:Fin n,nextCol Jn 0≤c.val→c.val<Jn 0→∀a:Fin f,0≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip1:∀c:Fin n,nextCol Jn 1≤c.val→c.val<Jn 1→∀a:Fin f,1≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip2:∀c:Fin n,nextCol Jn 2≤c.val→c.val<Jn 2→∀a:Fin f,2≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip3:∀c:Fin n,nextCol Jn 3≤c.val→c.val<Jn 3→∀a:Fin f,3≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip4:∀c:Fin n,nextCol Jn 4≤c.val→c.val<Jn 4→∀a:Fin f,4≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip5:∀c:Fin n,nextCol Jn 5≤c.val→c.val<Jn 5→∀a:Fin f,5≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip6:∀c:Fin n,nextCol Jn 6≤c.val→c.val<Jn 6→∀a:Fin f,6≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip7:∀c:Fin n,nextCol Jn 7≤c.val→c.val<Jn 7→∀a:Fin f,7≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip8:∀c:Fin n,nextCol Jn 8≤c.val→c.val<Jn 8→∀a:Fin f,8≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip9:∀c:Fin n,nextCol Jn 9≤c.val→c.val<Jn 9→∀a:Fin f,9≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip10:∀c:Fin n,nextCol Jn 10≤c.val→c.val<Jn 10→∀a:Fin f,10≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip11:∀c:Fin n,nextCol Jn 11≤c.val→c.val<Jn 11→∀a:Fin f,11≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip12:∀c:Fin n,nextCol Jn 12≤c.val→c.val<Jn 12→∀a:Fin f,12≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip13:∀c:Fin n,nextCol Jn 13≤c.val→c.val<Jn 13→∀a:Fin f,13≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip14:∀c:Fin n,nextCol Jn 14≤c.val→c.val<Jn 14→∀a:Fin f,14≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip15:∀c:Fin n,nextCol Jn 15≤c.val→c.val<Jn 15→∀a:Fin f,15≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip16:∀c:Fin n,nextCol Jn 16≤c.val→c.val<Jn 16→∀a:Fin f,16≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip17:∀c:Fin n,nextCol Jn 17≤c.val→c.val<Jn 17→∀a:Fin f,17≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip18:∀c:Fin n,nextCol Jn 18≤c.val→c.val<Jn 18→∀a:Fin f,18≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip19:∀c:Fin n,nextCol Jn 19≤c.val→c.val<Jn 19→∀a:Fin f,19≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip20:∀c:Fin n,nextCol Jn 20≤c.val→c.val<Jn 20→∀a:Fin f,20≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip21:∀c:Fin n,nextCol Jn 21≤c.val→c.val<Jn 21→∀a:Fin f,21≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip22:∀c:Fin n,nextCol Jn 22≤c.val→c.val<Jn 22→∀a:Fin f,22≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip23:∀c:Fin n,nextCol Jn 23≤c.val→c.val<Jn 23→∀a:Fin f,23≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip24:∀c:Fin n,nextCol Jn 24≤c.val→c.val<Jn 24→∀a:Fin f,24≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip25:∀c:Fin n,nextCol Jn 25≤c.val→c.val<Jn 25→∀a:Fin f,25≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip26:∀c:Fin n,nextCol Jn 26≤c.val→c.val<Jn 26→∀a:Fin f,26≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip27:∀c:Fin n,nextCol Jn 27≤c.val→c.val<Jn 27→∀a:Fin f,27≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip28:∀c:Fin n,nextCol Jn 28≤c.val→c.val<Jn 28→∀a:Fin f,28≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip29:∀c:Fin n,nextCol Jn 29≤c.val→c.val<Jn 29→∀a:Fin f,29≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip30:∀c:Fin n,nextCol Jn 30≤c.val→c.val<Jn 30→∀a:Fin f,30≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip31:∀c:Fin n,nextCol Jn 31≤c.val→c.val<Jn 31→∀a:Fin f,31≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip32:∀c:Fin n,nextCol Jn 32≤c.val→c.val<Jn 32→∀a:Fin f,32≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip33:∀c:Fin n,nextCol Jn 33≤c.val→c.val<Jn 33→∀a:Fin f,33≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip34:∀c:Fin n,nextCol Jn 34≤c.val→c.val<Jn 34→∀a:Fin f,34≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip35:∀c:Fin n,nextCol Jn 35≤c.val→c.val<Jn 35→∀a:Fin f,35≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip36:∀c:Fin n,nextCol Jn 36≤c.val→c.val<Jn 36→∀a:Fin f,36≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip37:∀c:Fin n,nextCol Jn 37≤c.val→c.val<Jn 37→∀a:Fin f,37≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skip38:∀c:Fin n,nextCol Jn 38≤c.val→c.val<Jn 38→∀a:Fin f,38≤a.val→(PU a.val c.val).plus=0:=by decide +kernel
lemma skipF:∀t:Fin f,∀c:Fin n,nextCol Jn t.val≤c.val→c.val<Jn t.val→∀a:Fin f,t.val≤a.val→(PU a.val c.val).plus=0:=by
 intro t
 fin_cases t
 · exact skip0
 · exact skip1
 · exact skip2
 · exact skip3
 · exact skip4
 · exact skip5
 · exact skip6
 · exact skip7
 · exact skip8
 · exact skip9
 · exact skip10
 · exact skip11
 · exact skip12
 · exact skip13
 · exact skip14
 · exact skip15
 · exact skip16
 · exact skip17
 · exact skip18
 · exact skip19
 · exact skip20
 · exact skip21
 · exact skip22
 · exact skip23
 · exact skip24
 · exact skip25
 · exact skip26
 · exact skip27
 · exact skip28
 · exact skip29
 · exact skip30
 · exact skip31
 · exact skip32
 · exact skip33
 · exact skip34
 · exact skip35
 · exact skip36
 · exact skip37
 · exact skip38
lemma hLower:LowerUnit PL f:=by
 refine ⟨?_,?_⟩
 · intro r hr;exact diagF ⟨r,hr⟩
 · intro r a hr hra ha;exact lowF ⟨r,hr⟩ ⟨a,ha⟩ hra
lemma conditions:PlanConditions PL PU Jn Kn oF n:=by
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
 · intro t ht c hcl hcu a hat haf;exact skipF ⟨t,ht⟩ ⟨c,by exact lt_trans hcu (show Jn t<n from colB ⟨t,ht⟩)⟩ hcl hcu ⟨a,haf⟩ hat
lemma only_plan:PLUPlan PL PU (oF 0) (oF f) (pivotCols n hn Jn f) (doneCols n hn (nextCol Jn f)):=
 certificate_plan PL PU Jn Kn oF hn conditions f (le_refl _)
#print axioms only_plan
#print axioms hLower
end RR1296D4B2AuditPLURadixOnlyShape
