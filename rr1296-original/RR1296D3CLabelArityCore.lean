import Lean
namespace RR1296D3CLabelArityCore
abbrev Label := (Fin 4→Fin 2) × (Fin 4→Fin 3)
def W (b:Label):Nat :=
  3*(b.1 0).val+3*(b.1 1).val+6*(b.1 2).val+6*(b.1 3).val+
  (b.2 0).val+2*(b.2 1).val+4*(b.2 2).val+4*(b.2 3).val
def N (b:Label):Nat := 6+(11+W b)/3
def rows (b:Label):Nat:=3*N b-9
def cols (b:Label):Nat:=3*N b-3
theorem weight_bound (b:Label): W b≤40 := by
  have h0:=(b.1 0).isLt
  have h1:=(b.1 1).isLt
  have h2:=(b.1 2).isLt
  have h3:=(b.1 3).isLt
  have h4:=(b.2 0).isLt
  have h5:=(b.2 1).isLt
  have h6:=(b.2 2).isLt
  have h7:=(b.2 3).isLt
  unfold W
  omega
theorem n_bound (b:Label):9≤N b ∧ N b≤23 := by
  have h:=weight_bound b
  unfold N
  omega
theorem row_bound (b:Label):18≤rows b ∧ rows b≤60 := by
  have h:=n_bound b
  unfold rows
  omega
theorem col_bound (b:Label):24≤cols b ∧ cols b≤66 := by
  have h:=n_bound b
  unfold cols
  omega
theorem col_eq_row_add6 (b:Label): cols b=rows b+6 := by
  have h:=n_bound b
  unfold cols rows
  omega
def leading (b:Label)(r:Fin (rows b)):Fin (cols b) :=
  ⟨r.val,by have h:=r.isLt; rw [col_eq_row_add6]; omega⟩
def free (b:Label)(r:Fin 6):Fin (cols b) :=
  ⟨rows b+r.val,by have h:=r.isLt; rw [col_eq_row_add6]; omega⟩
theorem leading_inj (b:Label)(i j:Fin (rows b))(h:leading b i=leading b j):i=j := by
  have h1 := congrArg (fun t : Fin (cols b) => t.val) h
  change i.val=j.val at h1
  exact Fin.ext h1
theorem free_inj (b:Label)(i j:Fin 6)(h:free b i=free b j):i=j := by
  have h1:=congrArg Fin.val h
  change rows b+i.val=rows b+j.val at h1
  exact Fin.ext (by omega)
theorem leading_free_ne (b:Label)(i:Fin (rows b))(j:Fin 6):
    leading b i ≠ free b j := by
  intro h
  have h1:=congrArg Fin.val h
  change i.val=rows b+j.val at h1
  have h2:=i.isLt
  omega
theorem leading_or_free (b:Label)(j:Fin (cols b)):
    (∃ i,leading b i=j) ∨ (∃ i,free b i=j) := by
  by_cases h:j.val<rows b
  · exact Or.inl ⟨⟨j.val,h⟩,Fin.ext rfl⟩
  · have h1:=j.isLt
    have h2:=col_eq_row_add6 b
    refine Or.inr ⟨⟨j.val-rows b,by omega⟩,Fin.ext ?_⟩
    change rows b+(j.val-rows b)=j.val
    omega
#print axioms weight_bound
#print axioms n_bound
#print axioms row_bound
#print axioms col_bound
#print axioms col_eq_row_add6
#print axioms leading_inj
#print axioms free_inj
#print axioms leading_free_ne
#print axioms leading_or_free
end RR1296D3CLabelArityCore
