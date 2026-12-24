import D6DirectWeightedBasisCore
namespace D6RankTwoSparseCore
open D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def denseDot (js:List Nat)(f g:Nat→Six Int):Six Int:=
 match js with
 | []=>zero6
 | j::ks=>add6 (mul6 (f j) (g j)) (denseDot ks f g)
def sparseDot (row:List (Nat×Six Int))(g:Nat→Six Int):Six Int:=
 match row with
 | []=>zero6
 | (j,v)::ks=>add6 (mul6 v (g j)) (sparseDot ks g)
def sparseRows (js:List Nat)(f:Nat→Six Int):List (Nat×Six Int):=
 (js.map (fun j=>(j,f j))).filter (fun z=>decide (z.2≠zero6))
theorem mul_zero_left (a:Six Int):mul6 zero6 a=zero6:=by
 unfold mul6 mul3 add3 sub3 zero6 zero3
 dsimp
 congr 1 <;> congr 1 <;> omega
theorem dense_sparse (js:List Nat)(f g:Nat→Six Int):denseDot js f g=sparseDot (sparseRows js f) g:=by
 induction js with
 | nil=>rfl
 | cons j ks ih=>
   by_cases h:f j=zero6
   · have H:sparseRows (j::ks) f=sparseRows ks f:=by simp [sparseRows,h]
     rw [H]
     simp only [denseDot,h,mul_zero_left,add6_zero_left,ih]
   · have H:sparseRows (j::ks) f=(j,f j)::sparseRows ks f:=by simp [sparseRows,h]
     rw [H]
     simp only [denseDot,sparseDot,ih]
theorem sparse_filter (js:List Nat)(f:Nat→Six Int)(p:Nat→Bool):
 sparseRows (js.filter p) f=(sparseRows js f).filter (fun z=>p z.1):=by
 induction js with
 | nil=>rfl
 | cons j ks ih=>
   by_cases hp:p j=true
   · by_cases hf:f j=zero6
     · simp [sparseRows,hp,hf] at ih ⊢
       exact ih
     · simp [sparseRows,hp,hf] at ih ⊢
       exact ih
   · have H:p j=false:=by cases h:p j <;> simp_all
     by_cases hf:f j=zero6
     · simp [sparseRows,H,hf] at ih ⊢
       exact ih
     · simp [sparseRows,H,hf] at ih ⊢
       exact ih
theorem sparse_range_prefix (m n:Nat)(h:List.range m=(List.range n).filter (fun j=>decide (j<m)))(f:Nat→Six Int):
 sparseRows (List.range m) f=(sparseRows (List.range n) f).filter (fun z=>decide (z.1<m)):=by
 rw [h,sparse_filter]
#print axioms mul_zero_left
#print axioms dense_sparse
#print axioms sparse_filter
#print axioms sparse_range_prefix
end D6RankTwoSparseCore
