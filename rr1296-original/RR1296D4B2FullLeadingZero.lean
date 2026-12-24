import RR1296D4B2GeneralActualRawKernel
namespace RR1296D4B2FullLeadingZero
open Matrix
variable {K:Type*}[Field K]{n f:Nat}
def fullRows (F:Matrix (Fin f) (Fin n) K)(V:Matrix (Fin 18) (Fin n) K):Matrix (Fin f⊕Fin 18) (Fin n) K:=
 Sum.elim F V
lemma full_leading_zero (F:Matrix (Fin f) (Fin n) K)(V:Matrix (Fin 18) (Fin n) K)
 (S:(Fin f⊕Fin 18)⊕Fin 6≃Fin n)
 (hdet:((fullRows F V).submatrix id (fun j=>S (.inl j))).det≠0)
 (v:Fin n→K)(hF:F*ᵥv=0)(hV:V*ᵥv=0)
 (htail:∀j,v (S (.inr j))=0):v=0:=by
 classical
 have H:(fullRows F V)*ᵥv=0:=by
  funext r
  cases r with
  | inl i=>exact congrFun hF i
  | inr i=>exact congrFun hV i
 have Hp:((fullRows F V).submatrix id (fun j=>S (.inl j)))*ᵥ(fun j=>v (S (.inl j)))=0:=by
  funext r
  have hh:=congrFun H r
  change (∑ j:Fin n,fullRows F V r j*v j)=0 at hh
  rw [←S.sum_comp (fun j:Fin n=>fullRows F V r j*v j),Fintype.sum_sum_type] at hh
  simp only [htail,mul_zero,Finset.sum_const_zero,add_zero] at hh
  exact hh
 have hz:=Matrix.eq_zero_of_mulVec_eq_zero hdet Hp
 funext j
 obtain ⟨k,rfl⟩:=S.surjective j
 cases k with
 | inl k=>exact congrFun hz k
 | inr k=>exact htail k
#print axioms full_leading_zero
end RR1296D4B2FullLeadingZero

