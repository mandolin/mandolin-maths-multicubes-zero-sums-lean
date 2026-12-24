import RR1296D4B2ActualGaussianPivotStep
namespace RR1296D4B2ActualGaussianTrace
open Matrix RR1296D4B2ActualGaussianPivotStep
variable {K J:Type*}[Field K][Fintype J]{f:Nat}
set_option maxHeartbeats 1200000
lemma pivot_preserves_previous (M:Matrix (Fin f) J K)(t k s:Fin f)(j jold:J)
 (hst:s.val<t.val)(htk:t.val≤k.val)
 (hold:∀r,M r jold=if r=s then 1 else 0):
 ∀r,pivotStep M t k j r jold=if r=s then 1 else 0:=by
 have hst':s≠t:=by intro H;omega
 have hsk:s≠k:=by intro H;omega
 have Hs:Equiv.swap t k s=s:=by simp [Equiv.swap_apply_of_ne_of_ne,hst',hsk]
 have Hswap:∀r,swapRows M t k r jold=if r=s then 1 else 0:=by
  intro r
  rw [swapRows,hold]
  have H:Equiv.swap t k r=s↔r=s:=by
   constructor
   · intro h;apply (Equiv.swap t k).injective;rw [h,Hs]
   · rintro rfl;exact Hs
  simp [H]
 let A:=swapRows M t k
 let B:=scaleRow A t (A t j)⁻¹
 have Hscale:∀r,B r jold=if r=s then 1 else 0:=by
  intro r;by_cases H:r=t
  · subst r;simp [B,scaleRow,A,Hswap,Ne.symm hst']
  · simp [B,scaleRow,A,H,Hswap]
 have Hzero:B t jold=0:=by rw [Hscale,if_neg (Ne.symm hst')]
 intro r
 change clearColumn B t j r jold=_
 by_cases H:r=t
 · simp [clearColumn,H,Hscale]
 · simp [clearColumn,H,Hzero,Hscale]
inductive Trace (F:Matrix (Fin f) J K):Matrix (Fin f) J K→List J→Prop where
 | nil : Trace F F []
 | next {R piv}(h:Trace F R piv)(hlen:piv.length<f)(k:Fin f)(hk:piv.length≤k.val)(j:J)
     (hn:R k j≠0)(fresh:j∉piv):
     Trace F (pivotStep R ⟨piv.length,hlen⟩ k j) (piv++[j])
lemma trace_kernel (F R:Matrix (Fin f) J K)(piv:List J)(h:Trace F R piv)(v:J→K):
 R*ᵥv=0↔F*ᵥv=0:=by
 induction h with
 | nil=>rfl
 | next h hlen k hk j hn fresh ih=>exact (actual_pivotStep_kernel _ _ _ _ hn v).trans ih
lemma trace_identity (F R:Matrix (Fin f) J K)(piv:List J)(h:Trace F R piv):
 ∀s:Fin piv.length,∀r:Fin f,R r piv[s.val]=if r.val=s.val then 1 else 0:=by
 induction h with
 | nil=>intro s;exact Fin.elim0 s
 | @next R piv h hlen k hk j hn fresh ih=>
   intro s r
   by_cases hs:s.val<piv.length
   · let v:Fin piv.length:=⟨s.val,hs⟩
     let t:Fin f:=⟨piv.length,hlen⟩
     let q:Fin f:=⟨s.val,by omega⟩
     have Hprev:∀a:Fin f,R a piv[v.val]=if a=q then 1 else 0:=by
      intro a
      simpa [q,v,Fin.ext_iff] using ih v a
     have H:=pivot_preserves_previous R t k q j piv[v.val] (by exact hs) hk Hprev r
     rw [List.getElem_append_left hs]
     simpa [v,t,q,Fin.ext_iff] using H
   · have he:s.val=piv.length:=by have H:=s.isLt;simp at H;omega
     have H:=actual_pivotStep_new_column R ⟨piv.length,hlen⟩ k j hn r
     rw [List.getElem_append_right (by omega)]
     simp [he,Fin.ext_iff] at H ⊢
     exact H
#print axioms pivot_preserves_previous
#print axioms trace_kernel
#print axioms trace_identity
end RR1296D4B2ActualGaussianTrace
