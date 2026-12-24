import RR1296D4B2ActualGaussianScanner
namespace RR1296D4B2ActualPrefixScanner
open Matrix RR1296D4B2ActualGaussianPivotStep RR1296D4B2ActualGaussianTrace RR1296D4B2ActualGaussianExhaustion RR1296D4B2ActualGaussianScanner RR1296D4B2ActualFixedPrefixRank
variable {K J L:Type*}[Field K][Fintype J][Fintype L]{f:Nat}
set_option maxHeartbeats 1200000
def restrictCols (M:Matrix (Fin f) J K)(e:L→J):Matrix (Fin f) L K:=fun r j=>M r (e j)
lemma restrict_pivot (M:Matrix (Fin f) J K)(e:L→J)(t k:Fin f)(j:L):
 restrictCols (pivotStep M t k (e j)) e=pivotStep (restrictCols M e) t k j:=rfl
lemma scan_restrict_surjective (F R:Matrix (Fin f) J K)(piv done:List J)(h:Scan F R piv done)(e:L→J)
 (hP:∀j∈piv,∃k,e k=j)(hF:Function.Surjective fun x=>restrictCols F e*ᵥx):
 Function.Surjective fun x=>restrictCols R e*ᵥx:=by
 induction h with
 | nil=>exact hF
 | skip h j fresh hz ih=>exact ih hP
 | @pivot R piv done h hlen k hk j hn fresh hp ih=>
   obtain ⟨q,hq⟩:=hP j (by simp)
   have hprev:∀l∈piv,∃a,e a=l:=by
    intro l hl
    exact hP l (List.mem_append_left _ hl)
   have H:=ih hprev
   rw [←hq,restrict_pivot]
   apply pivot_surjective _ _ _ _
   · simpa [restrictCols,hq] using hn
   · exact H
lemma scan_prefix_exhausted_full (F R:Matrix (Fin f) J K)(piv done:List J)(h:Scan F R piv done)(e:L→J)
 (hP:∀j∈piv,∃k,e k=j)(hF:Function.Surjective fun x=>restrictCols F e*ᵥx)
 (hdone:∀j:L,e j∈done)(hlen:piv.length≤f):piv.length=f:=by
 by_contra H
 have hl:piv.length<f:=by omega
 let r:Fin f:=⟨piv.length,hl⟩
 have hsurj:=scan_restrict_surjective F R piv done h e hP hF
 obtain ⟨x,hx⟩:=hsurj (fun _=>1)
 have Hx:=congrFun hx r
 have hz:∀j:L,R r (e j)=0:=by
  intro j;exact scan_zeroBelow F R piv done h r (by rfl) (e j) (hdone j)
 simp [restrictCols,Matrix.mulVec,dotProduct,hz] at Hx
#print axioms restrict_pivot
#print axioms scan_restrict_surjective
#print axioms scan_prefix_exhausted_full
end RR1296D4B2ActualPrefixScanner

