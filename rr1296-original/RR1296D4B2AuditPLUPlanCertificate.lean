import RR1296D4B2AuditPLUPlanIndices
namespace RR1296D4B2AuditPLUPlanCertificate
open RR1296D4B2AuditFourAlgebra RR1296D4B2AuditFourArithmetic RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUPlanIndices
variable {f n:Nat}
def nextCol (J:Nat→Nat)(t:Nat):Nat:=if t=0 then 0 else J (t-1)+1
@[simp] lemma nextCol_zero (J:Nat→Nat):nextCol J 0=0:=rfl
@[simp] lemma nextCol_succ (J:Nat→Nat)(t:Nat):nextCol J (t+1)=J t+1:=by simp[nextCol]
structure PlanConditions (L U:Nat→Nat→Four)(J K:Nat→Nat)(O:Nat→Fin f→Fin f)(n:Nat):Prop where
 col_bound:∀t,t<f→J t<n
 col_increasing:∀a b,a<b→b<f→J a<J b
 row_bound:∀t,t<f→t≤K t∧K t<f
 selected:∀t (ht:t<f),O t ⟨K t,(row_bound t ht).2⟩=⟨t,ht⟩
 next_order:∀t (ht:t<f),O (t+1)=(fun r=>O t ((Equiv.swap ⟨t,ht⟩ ⟨K t,(row_bound t ht).2⟩) r))
 first_zero:∀t (ht:t<f) (r:Fin f),t ≤ Fin.val r → Fin.val r < K t → (L (O t r).val t).plus=0
 pivot_unit:∀t,t<f→allUnits (U t (J t))=true
 pivot_below_zero:∀t a,t<a→a<f→U a (J t)=zeroF
 skip_zero:∀t,t<f→∀c,nextCol J t≤c→c<J t→∀a,t≤a→a<f→(U a c).plus=0
lemma nextCol_le (L U:Nat→Nat→Four)(J K:Nat→Nat)(O:Nat→Fin f→Fin f)(C:PlanConditions L U J K O n)(t:Nat)(ht:t<f):nextCol J t≤J t:=by
 cases t with
 |zero=>simp
 |succ t=>rw[nextCol_succ];have H:=C.col_increasing t (t+1) (by omega) ht;omega
theorem certificate_plan (L U:Nat→Nat→Four)(J K:Nat→Nat)(O:Nat→Fin f→Fin f)
 (hn:0<n)(C:PlanConditions L U J K O n)(t:Nat)(ht:t≤f):
 PLUPlan L U (O 0) (O t) (pivotCols n hn J t) (doneCols n hn (nextCol J t)):=by
 induction t with
 |zero=>exact PLUPlan.nil
 |succ t ih=>
  have htf:t<f:=by omega
  have hBase:=ih (by omega)
  have hLo:=nextCol_le L U J K O C t htf
  have hJ:=C.col_bound t htf
  have hSkip:PLUPlan L U (O 0) (O t) (pivotCols n hn J t) (doneCols n hn (J t)):=by
   have H:=plan_skip_range L U (O 0) (O t) (pivotCols n hn J t) hn (nextCol J t) (J t-nextCol J t)
      (by omega) hBase (by intro c hc hc' a ha ha';exact C.skip_zero t htf c hc (by omega) a (by simpa using ha) ha')
   rwa [Nat.add_sub_of_le hLo] at H
  have hlen:(pivotCols n hn J t).length<f:=by simpa
  let k:Fin f:=⟨K t,(C.row_bound t htf).2⟩
  let j:Fin n:=colAt n hn (J t)
  have hk:(pivotCols n hn J t).length≤k.val:=by simpa [k] using (C.row_bound t htf).1
  have ho:O t k=⟨(pivotCols n hn J t).length,hlen⟩:=by simpa [k] using C.selected t htf
  have hfirst:∀r:Fin f,(pivotCols n hn J t).length ≤ Fin.val r → Fin.val r < Fin.val k → (L (O t r).val (pivotCols n hn J t).length).plus=0:=by
   intro r hr hrk
   simpa [k] using C.first_zero t htf r (by simpa using hr) hrk
  have hu:allUnits (U (pivotCols n hn J t).length j.val)=true:=by simpa [j,colAt_val hn hJ] using C.pivot_unit t htf
  have he:∀a,(pivotCols n hn J t).length<a→a<f→U a j.val=zeroF:=by
   intro a ha haf
   simpa [j,colAt_val hn hJ] using C.pivot_below_zero t a (by simpa using ha) haf
  have hfr:j∉doneCols n hn (J t):=fresh_done hn _ hJ
  have hfp:j∉pivotCols n hn J t:=fresh_pivot hn J t hJ (fun a ha=>C.col_increasing a t ha htf)
  have H:=PLUPlan.pivot hSkip hlen k hk j ho hfirst hu he hfr hfp
  rw [C.next_order t htf,pivotCols_succ,nextCol_succ,doneCols_succ]
  simpa [k,j] using H
#print axioms nextCol_le
#print axioms certificate_plan
end RR1296D4B2AuditPLUPlanCertificate


