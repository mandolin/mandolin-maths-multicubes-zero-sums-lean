import RR1296D4B2ActualFixedPrefixRank
namespace RR1296D4B2ActualGaussianScanner
open Matrix RR1296D4B2ActualGaussianPivotStep RR1296D4B2ActualGaussianTrace RR1296D4B2ActualFixedPrefixRank
variable {K J:Type*}[Field K][Fintype J]{f:Nat}
set_option maxHeartbeats 1500000
lemma zeroBelow_swap (M:Matrix (Fin f) J K)(t k:Fin f)(htk:t.val≤k.val)(j:J)
 (h:∀r:Fin f,t.val≤r.val→M r j=0):
 ∀r:Fin f,t.val≤r.val→swapRows M t k r j=0:=by
 intro r hr
 unfold swapRows
 by_cases ht:r=t
 · subst r;simpa using h k htk
 · by_cases hk:r=k
   · subst r;simpa using h t (by omega)
   · rw [Equiv.swap_apply_of_ne_of_ne ht hk]
     exact h r hr
lemma zeroBelow_pivot (M:Matrix (Fin f) J K)(t k:Fin f)(htk:t.val≤k.val)(j new:J)
 (h:∀r:Fin f,t.val≤r.val→M r j=0):
 ∀r:Fin f,t.val<r.val→pivotStep M t k new r j=0:=by
 intro r hr
 let A:=swapRows M t k
 have hA:=zeroBelow_swap M t k htk j h
 let B:=scaleRow A t (A t new)⁻¹
 have hB:∀x:Fin f,t.val≤x.val→B x j=0:=by
  intro x hx
  by_cases he:x=t
  · subst x;simp [B,scaleRow,A,hA _ (by omega)]
  · simp [B,scaleRow,A,he,hA _ hx]
 have hn:r≠t:=by intro he;omega
 change clearColumn B t new r j=0
 simp [clearColumn,hn,hB r (by omega),hB t (by omega)]
inductive Scan (F:Matrix (Fin f) J K):Matrix (Fin f) J K→List J→List J→Prop where
 | nil : Scan F F [] []
 | skip {R piv done}(h:Scan F R piv done)(j:J)(fresh:j∉done)
     (hz:∀r:Fin f,piv.length≤r.val→R r j=0):
     Scan F R piv (done++[j])
 | pivot {R piv done}(h:Scan F R piv done)(hlen:piv.length<f)(k:Fin f)(hk:piv.length≤k.val)
     (j:J)(hn:R k j≠0)(fresh:j∉done)(hp:j∉piv):
     Scan F (pivotStep R ⟨piv.length,hlen⟩ k j) (piv++[j]) (done++[j])
lemma scan_trace (F R:Matrix (Fin f) J K)(piv done:List J)(h:Scan F R piv done):Trace F R piv:=by
 induction h with
 | nil=>exact Trace.nil
 | skip h j fresh hz ih=>exact ih
 | pivot h hlen k hk j hn fresh hp ih=>exact Trace.next ih hlen k hk j hn hp
lemma scan_zeroBelow (F R:Matrix (Fin f) J K)(piv done:List J)(h:Scan F R piv done):
 ∀r:Fin f,piv.length≤r.val→∀j∈done,R r j=0:=by
 induction h with
 | nil=>simp
 | skip h j fresh hz ih=>
   intro r hr a ha
   simp only [List.mem_append,List.mem_singleton] at ha
   rcases ha with ha|rfl
   · exact ih r hr a ha
   · exact hz r hr
 | @pivot R piv done h hlen k hk j hn fresh hp ih=>
   intro r hr a ha
   simp only [List.length_append,List.length_singleton] at hr
   simp only [List.mem_append,List.mem_singleton] at ha
   rcases ha with ha|rfl
   · exact zeroBelow_pivot R ⟨piv.length,hlen⟩ k hk a j (fun x hx=>ih x hx a ha) r (by change piv.length<r.val;omega)
   · rw [actual_pivotStep_new_column R ⟨piv.length,hlen⟩ k a hn r]
     apply if_neg;intro he;have hv:=congrArg Fin.val he;change r.val=piv.length at hv;omega
lemma scan_exhausted_full {n:Nat}(C:Matrix (Fin (f+n)) (Fin (f+n)) K)(hC:C.det≠0)
 (R:Matrix (Fin f) (Fin (f+n)) K)(piv done:List (Fin (f+n)))
 (h:Scan (fixedPrefix C) R piv done)(hp:piv.length≤f)(hd:∀j,j∈done):
 piv.length=f:=by
 apply source_scan_exhaustion C hC R piv (scan_trace _ _ _ _ h) hp
 intro r hr j
 exact scan_zeroBelow _ _ _ _ h r hr j (hd j)
#print axioms scan_trace
#print axioms scan_zeroBelow
#print axioms scan_exhausted_full
end RR1296D4B2ActualGaussianScanner

