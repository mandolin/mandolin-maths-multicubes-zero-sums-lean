import RR1296D4B2AuditPLUProbeStep
import RR1296D4B2AuditPLUPlanIndices
namespace RR1296D4B2AuditPLUProbeTrace
open RR1296D4B2MasterModSample RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotFourTrace RR1296D4B2ActualRawSourceScan RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditPLUActualStep RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUProbeStep RR1296D4B2AuditPLUPlanIndices
variable {f n:Nat}
theorem plu_plan_probe_first_source (C:Fin n→Prop)(L U:Nat→Nat→Four)(F:RawM (f:=f) (n:=n))(ord0 ord:Fin f→Fin f)
 (piv done:List (Fin n))(h:PLUPlan L U ord0 ord piv done)(hL:LowerUnit L f)
 (hF:∀r c,goodRaw (F r c))(hT:TailEqProbe C L U F ord0 0)(hDone:∀j∈done,C j):
 ∃R,FirstSourceScan F R piv done ∧ TailEqProbe C L U R ord piv.length ∧ ∀r c,goodRaw (R r c):=by
 induction h with
 | nil=>exact ⟨F,FirstSourceScan.nil,hT,hF⟩
 | @skip ord piv done h j fresh hz ih=>
   have hd:∀k∈done,C k:=by intro k hk;exact hDone k (List.mem_append_left _ hk)
   have hj:C j:=hDone j (by simp)
   obtain ⟨R,hS,hR,hG⟩:=ih hd
   exact ⟨R,FirstSourceScan.skip hS j fresh (RR1296D4B2AuditPLUProbeStep.actual_skip_from_U C L U R ord piv.length j hj hR hz),hR,hG⟩
 | @pivot ord piv done h hlen k hk j ho hfirst hU hE fresh hp ih=>
   have hd:∀a∈done,C a:=by intro a ha;exact hDone a (List.mem_append_left _ ha)
   have hj:C j:=hDone j (by simp)
   obtain ⟨R,hS,hR,hG⟩:=ih hd
   let t:Fin f:=⟨piv.length,hlen⟩
   have hP:=RR1296D4B2AuditPLUProbeStep.actual_selected_fourGood C L U R ord t k j hj hk ho hL hR hU
   have hfirstR:∀ (r : Fin f), piv.length ≤ Fin.val r → Fin.val r < Fin.val k → modRaw (R r j)=0:=by
    intro r hr hrk
    exact RR1296D4B2AuditPLUProbeStep.actual_first_predecessor_zero C L U R ord t r j hj hr hR hE (hfirst r hr hrk)
   refine ⟨rawPivot R t k j,FirstSourceScan.pivot hS hlen k hk j hP hfirstR fresh hp,?_,source_four_pivot_good _ _ _ _ hG hP⟩
   simpa only [List.length_append,List.length_singleton] using RR1296D4B2AuditPLUProbeStep.actual_PLU_tail_step C L U R ord t k j hj hk ho hL hG hR hU hE
lemma doneCols_probe (hn:0<n)(m:Nat)(hm:m≤n):
 ∀j∈doneCols n hn m,j.val<m:=by
 intro j hj
 obtain ⟨a,ha,he⟩:=List.mem_map.mp hj
 have hab:a<m:=List.mem_range.mp ha
 rw [←he,colAt_val hn (by omega)]
 exact hab
#print axioms plu_plan_probe_first_source
#print axioms doneCols_probe
end RR1296D4B2AuditPLUProbeTrace
