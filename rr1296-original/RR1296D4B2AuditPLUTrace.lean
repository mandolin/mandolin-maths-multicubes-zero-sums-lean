import RR1296D4B2AuditPLUActualStep
import RR1296D4B2ActualRawSourceScan
namespace RR1296D4B2AuditPLUTrace
open RR1296D4B2MasterModSample RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotFourTrace RR1296D4B2ActualRawSourceScan RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditPLUActualStep
variable {f n:Nat}
inductive PLUPlan (L U:Nat→Nat→Four)(ord0:Fin f→Fin f):
 (Fin f→Fin f)→List (Fin n)→List (Fin n)→Prop where
 | nil:PLUPlan L U ord0 ord0 [] []
 | skip {ord piv done}(h:PLUPlan L U ord0 ord piv done)(j:Fin n)(fresh:j∉done)
     (hz:∀a,piv.length≤a→a<f→(U a j.val).plus=0):
     PLUPlan L U ord0 ord piv (done++[j])
 | pivot {ord piv done}(h:PLUPlan L U ord0 ord piv done)(hlen:piv.length<f)
     (k:Fin f)(hk:piv.length≤k.val)(j:Fin n)(ho:ord k=⟨piv.length,hlen⟩)
     (hfirst:∀ (r : Fin f), piv.length ≤ Fin.val r → Fin.val r < Fin.val k → (L (ord r).val piv.length).plus=0)
     (hU:allUnits (U piv.length j.val)=true)(hE:∀a,piv.length<a→a<f→U a j.val=zeroF)
     (fresh:j∉done)(hp:j∉piv):
     PLUPlan L U ord0 (fun r=>ord ((Equiv.swap ⟨piv.length,hlen⟩ k) r)) (piv++[j]) (done++[j])
inductive FirstSourceScan (F:RawM (f:=f) (n:=n)):RawM (f:=f) (n:=n)→List (Fin n)→List (Fin n)→Prop where
 | nil:FirstSourceScan F F [] []
 | skip {R piv done}(h:FirstSourceScan F R piv done)(j:Fin n)(fresh:j∉done)
     (hz:∀ (r : Fin f), piv.length ≤ Fin.val r → modRaw (R r j)=0):
     FirstSourceScan F R piv (done++[j])
 | pivot {R piv done}(h:FirstSourceScan F R piv done)(hlen:piv.length<f)
     (k:Fin f)(hk:piv.length≤k.val)(j:Fin n)(hf:fourGood (R k j))
     (hfirst:∀ (r : Fin f), piv.length ≤ Fin.val r → Fin.val r < Fin.val k → modRaw (R r j)=0)
     (fresh:j∉done)(hp:j∉piv):
     FirstSourceScan F (rawPivot R ⟨piv.length,hlen⟩ k j) (piv++[j]) (done++[j])
lemma first_source_to_scan (F R:RawM (f:=f) (n:=n))(piv done:List (Fin n))(h:FirstSourceScan F R piv done):SourceScan F R piv done:=by
 induction h with
 | nil=>exact SourceScan.nil
 | skip h j fresh hz ih=>exact SourceScan.skip ih j fresh hz
 | pivot h hl k hk j hf hfirst fresh hp ih=>exact SourceScan.pivot ih hl k hk j hf fresh hp
theorem plu_plan_first_source (L U:Nat→Nat→Four)(F:RawM (f:=f) (n:=n))(ord0 ord:Fin f→Fin f)
 (piv done:List (Fin n))(h:PLUPlan L U ord0 ord piv done)(hL:LowerUnit L f)
 (hF:∀r c,goodRaw (F r c))(hT:TailEq L U F ord0 0):
 ∃R,FirstSourceScan F R piv done ∧ TailEq L U R ord piv.length ∧ ∀r c,goodRaw (R r c):=by
 induction h with
 | nil=>exact ⟨F,FirstSourceScan.nil,hT,hF⟩
 | @skip ord piv done h j fresh hz ih=>
   obtain ⟨R,hS,hR,hG⟩:=ih
   exact ⟨R,FirstSourceScan.skip hS j fresh (actual_skip_from_U L U R ord piv.length j hR hz),hR,hG⟩
 | @pivot ord piv done h hlen k hk j ho hfirst hU hE fresh hp ih=>
   obtain ⟨R,hS,hR,hG⟩:=ih
   let t:Fin f:=⟨piv.length,hlen⟩
   have hP:=actual_selected_fourGood L U R ord t k j hk ho hL hR hU
   have hfirstR:∀ (r : Fin f), piv.length ≤ Fin.val r → Fin.val r < Fin.val k → modRaw (R r j)=0:=by
    intro r hr hrk
    exact actual_first_predecessor_zero L U R ord t r j hr hR hE (hfirst r hr hrk)
   refine ⟨rawPivot R t k j,FirstSourceScan.pivot hS hlen k hk j hP hfirstR fresh hp,?_,source_four_pivot_good _ _ _ _ hG hP⟩
   simpa only [List.length_append,List.length_singleton] using actual_PLU_tail_step L U R ord t k j hk ho hL hG hR hU hE
#print axioms first_source_to_scan
#print axioms plu_plan_first_source
end RR1296D4B2AuditPLUTrace


