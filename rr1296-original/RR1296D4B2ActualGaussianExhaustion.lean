import RR1296D4B2ActualGaussianTraceBasis
namespace RR1296D4B2ActualGaussianExhaustion
open Matrix RR1296D4B2ActualGaussianPivotStep RR1296D4B2ActualGaussianTrace
variable {K I J:Type*}[Field K][Fintype J][DecidableEq I]
set_option maxHeartbeats 1000000
lemma swap_surjective (M:Matrix I J K)(t k:I)(h:Function.Surjective fun x=>M*ᵥx):
 Function.Surjective fun x=>swapRows M t k*ᵥx:=by
 intro y
 obtain ⟨x,hx⟩:=h (fun r=>y ((Equiv.swap t k) r))
 refine ⟨x,?_⟩
 funext r
 have H:=congrFun hx ((Equiv.swap t k) r)
 simpa [swapRows,Matrix.mulVec,dotProduct] using H
lemma scale_surjective (M:Matrix I J K)(t:I)(a:K)(ha:a≠0)(h:Function.Surjective fun x=>M*ᵥx):
 Function.Surjective fun x=>scaleRow M t a*ᵥx:=by
 intro y
 obtain ⟨x,hx⟩:=h (fun r=>if r=t then a⁻¹*y r else y r)
 refine ⟨x,?_⟩
 dsimp only at hx
 funext r;change (scaleRow M t a*ᵥx) r=y r;rw [scaleRow_apply,hx]
 by_cases hr:r=t <;> simp [hr,ha,←mul_assoc]
lemma clear_surjective (M:Matrix I J K)(t:I)(j:J)(h:Function.Surjective fun x=>M*ᵥx):
 Function.Surjective fun x=>clearColumn M t j*ᵥx:=by
 intro y
 obtain ⟨x,hx⟩:=h (fun r=>if r=t then y r else y r+M r j*y t)
 refine ⟨x,?_⟩
 dsimp only at hx
 funext r;change (clearColumn M t j*ᵥx) r=y r;rw [clearColumn_apply,hx]
 by_cases hr:r=t <;> simp [hr]
lemma pivot_surjective (M:Matrix I J K)(t k:I)(j:J)(hn:M k j≠0)(h:Function.Surjective fun x=>M*ᵥx):
 Function.Surjective fun x=>pivotStep M t k j*ᵥx:=by
 unfold pivotStep
 apply clear_surjective
 apply scale_surjective
 · simp [swapRows,hn]
 · exact swap_surjective M t k h
lemma trace_surjective {f:Nat}(F R:Matrix (Fin f) J K)(piv:List J)(h:Trace F R piv)
 (hs:Function.Surjective fun x=>F*ᵥx):Function.Surjective fun x=>R*ᵥx:=by
 induction h with
 | nil => exact hs
 | next h hlen k hk j hn fresh ih=> exact pivot_surjective _ _ _ _ hn ih
lemma no_unfilled_zero_row {f:Nat}(F R:Matrix (Fin f) J K)(piv:List J)(h:Trace F R piv)
 (hs:Function.Surjective fun x=>F*ᵥx)(r:Fin f):¬∀j,R r j=0:=by
 intro hz
 obtain ⟨x,hx⟩:=trace_surjective F R piv h hs (fun _=>1)
 have H:=congrFun hx r
 simp [Matrix.mulVec,dotProduct,hz] at H
#print axioms trace_surjective
#print axioms no_unfilled_zero_row
end RR1296D4B2ActualGaussianExhaustion


