import D6RankTwoSparseCore
import D6RankTwo538Coeff
namespace D6RankTwo538Sparse
open D6RankTwoSparseCore D6RankTwo538Det D6RankTwo538Coeff D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def Vfull : List (Nat×Six Int):=[(20,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(35,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩)]
def Wfull : List (Nat×Six Int):=[(19,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩)]
def Vlead : List (Nat×Six Int):=Vfull.filter (fun z=>decide (z.1<27))
def Wlead : List (Nat×Six Int):=Wfull.filter (fun z=>decide (z.1<27))
theorem vfull_exact:sparseRows (List.range 51) vI=Vfull:=by decide +kernel
theorem wfull_exact:sparseRows (List.range 51) wI=Wfull:=by decide +kernel
theorem range_exact:List.range 27=(List.range 51).filter (fun j=>decide (j<27)):=by decide +kernel
theorem vlead_exact:sparseRows (List.range 27) vI=Vlead:=by
 rw [sparse_range_prefix 27 51 range_exact,vfull_exact]
 rfl
theorem wlead_exact:sparseRows (List.range 27) wI=Wlead:=by
 rw [sparse_range_prefix 27 51 range_exact,wfull_exact]
 rfl
theorem exact_lengths:Vfull.length=12 ∧ Wfull.length=11 ∧ Vlead.length=5 ∧ Wlead.length=5:=by decide +kernel
theorem dotI_dense (js:List Nat)(f g:Nat→Six Int):dotI js f g=denseDot js f g:=by
 induction js with
 | nil=>rfl
 | cons j ks ih=>simp only [dotI,denseDot,ih]
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 51) vI g=sparseDot Vfull g:=by
 rw [dotI_dense,dense_sparse,vfull_exact]
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 51) wI g=sparseDot Wfull g:=by
 rw [dotI_dense,dense_sparse,wfull_exact]
theorem dot_vlead (g:Nat→Six Int):dotI (List.range 27) vI g=sparseDot Vlead g:=by
 rw [dotI_dense,dense_sparse,vlead_exact]
theorem dot_wlead (g:Nat→Six Int):dotI (List.range 27) wI g=sparseDot Wlead g:=by
 rw [dotI_dense,dense_sparse,wlead_exact]
theorem vx_sparse (k:Nat):vxI k=sparseDot Vfull (t0I k):=by
 unfold vxI
 rw [dot_vfull]
theorem wx_sparse (k:Nat):wxI k=sparseDot Wfull (t0I k):=by
 unfold wxI
 rw [dot_wfull]
theorem B11_sparse:B11=add6 (scalarI D6Direct536IntegralPivotData.D) (sparseDot Vlead (fun j=>oldCI j 12)):=by
 rw [←b11_exact]
 unfold b11I
 rw [dot_vlead]
theorem B12_sparse:B12=sparseDot Vlead (fun j=>oldCI j 13):=by
 rw [←b12_exact]
 unfold b12I
 rw [dot_vlead]
theorem B21_sparse:B21=sparseDot Wlead (fun j=>oldCI j 12):=by
 rw [←b21_exact]
 unfold b21I
 rw [dot_wlead]
theorem B22_sparse:B22=add6 (scalarI D6Direct536IntegralPivotData.D) (sparseDot Wlead (fun j=>oldCI j 13)):=by
 rw [←b22_exact]
 unfold b22I
 rw [dot_wlead]
#print axioms vfull_exact
#print axioms wfull_exact
#print axioms vlead_exact
#print axioms wlead_exact
#print axioms exact_lengths
#print axioms dotI_dense
#print axioms dot_vfull
#print axioms dot_wfull
#print axioms dot_vlead
#print axioms dot_wlead
#print axioms vx_sparse
#print axioms wx_sparse
#print axioms B11_sparse
#print axioms B12_sparse
#print axioms B21_sparse
#print axioms B22_sparse
end D6RankTwo538Sparse
