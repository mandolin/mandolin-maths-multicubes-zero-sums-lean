import RR1296D4B2AuditPLUTrace
namespace RR1296D4B2AuditPLUPlanIndices
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditPLUTrace
variable {f n:Nat}
def colAt (n:Nat)(hn:0<n)(j:Nat):Fin n:=⟨j%n,Nat.mod_lt _ hn⟩
def doneCols (n:Nat)(hn:0<n)(j:Nat):List (Fin n):=(List.range j).map (colAt n hn)
def pivotCols (n:Nat)(hn:0<n)(J:Nat→Nat)(t:Nat):List (Fin n):=(List.range t).map (fun a=>colAt n hn (J a))
@[simp] lemma colAt_val (hn:0<n)(h:j<n):(colAt n hn j).val=j:=Nat.mod_eq_of_lt h
@[simp] lemma doneCols_len (hn:0<n)(j:Nat):(doneCols n hn j).length=j:=by simp [doneCols]
@[simp] lemma pivotCols_len (hn:0<n)(J:Nat→Nat)(t:Nat):(pivotCols n hn J t).length=t:=by simp [pivotCols]
lemma doneCols_succ (hn:0<n)(j:Nat):doneCols n hn (j+1)=doneCols n hn j++[colAt n hn j]:=by simp [doneCols,List.range_succ]
lemma pivotCols_succ (hn:0<n)(J:Nat→Nat)(t:Nat):pivotCols n hn J (t+1)=pivotCols n hn J t++[colAt n hn (J t)]:=by simp [pivotCols,List.range_succ]
lemma fresh_done (hn:0<n)(j:Nat)(hj:j<n):colAt n hn j∉doneCols n hn j:=by
 intro H
 obtain ⟨a,ha,he⟩:=List.mem_map.mp H
 have hat:a<j:=List.mem_range.mp ha
 have E:=congrArg Fin.val he
 rw [colAt_val hn (by omega),colAt_val hn hj] at E
 omega
lemma fresh_pivot (hn:0<n)(J:Nat→Nat)(t:Nat)(ht:J t<n)
 (hJ:∀a,a<t→J a<J t):colAt n hn (J t)∉pivotCols n hn J t:=by
 intro H
 obtain ⟨a,ha,he⟩:=List.mem_map.mp H
 have ha':a<t:=List.mem_range.mp ha
 have h:=hJ a ha'
 have E:=congrArg Fin.val he
 rw [colAt_val hn (by omega),colAt_val hn ht] at E
 omega
lemma plan_skip_range (L U:Nat→Nat→Four)(ord0 ord:Fin f→Fin f)(piv:List (Fin n))(hn:0<n)
 (lo count:Nat)(hBound:lo+count≤n)
 (hPlan:PLUPlan L U ord0 ord piv (doneCols n hn lo))
 (hZero:∀j,lo≤j→j<lo+count→∀a,piv.length≤a→a<f→(U a j).plus=0):
 PLUPlan L U ord0 ord piv (doneCols n hn (lo+count)):=by
 induction count with
 |zero=>simpa using hPlan
 |succ count ih=>
  have hb:lo+count<n:=by omega
  have H:=ih (by omega) (by intro j hj h' a ha ha';exact hZero j hj (by omega) a ha ha')
  have Hnew:=PLUPlan.skip H (colAt n hn (lo+count)) (fresh_done hn _ hb)
    (by intro a ha haf;rw [colAt_val hn hb];apply hZero _ <;> omega)
  rw [show lo+(count+1)=lo+count+1 by omega,doneCols_succ]
  exact Hnew
#print axioms fresh_done
#print axioms fresh_pivot
#print axioms plan_skip_range
end RR1296D4B2AuditPLUPlanIndices

