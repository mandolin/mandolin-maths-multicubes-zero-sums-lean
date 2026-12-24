import RR1296D4B2FixedGaussianBasisKernel
namespace RR1296D4B2ActualGaussianPivotStep
open Matrix
variable {K I J:Type*}[Field K][Fintype J][DecidableEq I]
set_option maxHeartbeats 1200000
def swapRows (M:Matrix I J K)(t k:I):Matrix I J K:=fun r c=>M ((Equiv.swap t k) r) c
def scaleRow (M:Matrix I J K)(t:I)(a:K):Matrix I J K:=fun r c=>if r=t then a*M r c else M r c
def clearColumn (M:Matrix I J K)(t:I)(j:J):Matrix I J K:=fun r c=>
 if r=t then M r c else M r c-M r j*M t c
def pivotStep (M:Matrix I J K)(t k:I)(j:J):Matrix I J K:=
 let A:=swapRows M t k
 clearColumn (scaleRow A t (A t j)⁻¹) t j
lemma swapRows_kernel (M:Matrix I J K)(t k:I)(v:J→K):
 (swapRows M t k)*ᵥv=0↔M*ᵥv=0:=by
 constructor
 · intro H;funext r
   have HH:=congrFun H ((Equiv.swap t k) r)
   simpa [Matrix.mulVec,dotProduct,swapRows] using HH
 · intro H;funext r
   exact congrFun H ((Equiv.swap t k) r)
lemma scaleRow_apply (M:Matrix I J K)(t:I)(a:K)(v:J→K)(r:I):
 (scaleRow M t a*ᵥv) r=if r=t then a*(M*ᵥv) r else (M*ᵥv) r:=by
 by_cases hr:r=t
 · simp [scaleRow,Matrix.mulVec,dotProduct,hr,Finset.mul_sum,mul_assoc]
 · simp [scaleRow,Matrix.mulVec,dotProduct,hr]
lemma scaleRow_kernel (M:Matrix I J K)(t:I)(a:K)(ha:a≠0)(v:J→K):
 scaleRow M t a*ᵥv=0↔M*ᵥv=0:=by
 constructor
 · intro H;funext r
   have HH:=congrFun H r
   rw [scaleRow_apply] at HH
   by_cases hr:r=t
   · simp [hr,ha] at HH
     simpa [hr] using HH
   · simpa [hr] using HH
 · intro H;funext r
   rw [scaleRow_apply,H]
   simp
lemma clearColumn_apply (M:Matrix I J K)(t:I)(j:J)(v:J→K)(r:I):
 (clearColumn M t j*ᵥv) r=if r=t then (M*ᵥv) t else (M*ᵥv) r-M r j*(M*ᵥv) t:=by
 by_cases hr:r=t
 · simp [clearColumn,Matrix.mulVec,dotProduct,hr]
 · simp [clearColumn,Matrix.mulVec,dotProduct,hr,Finset.sum_sub_distrib,sub_mul,Finset.mul_sum,mul_assoc]
lemma clearColumn_kernel (M:Matrix I J K)(t:I)(j:J)(v:J→K):
 clearColumn M t j*ᵥv=0↔M*ᵥv=0:=by
 constructor
 · intro H
   have ht: (M*ᵥv) t=0:=by
    have HH:=congrFun H t
    simpa [clearColumn_apply] using HH
   funext r
   have HH:=congrFun H r
   rw [clearColumn_apply] at HH
   by_cases hr:r=t
   · simpa [hr] using ht
   · simpa [hr,ht] using HH
 · intro H
   funext r;rw [clearColumn_apply,H];simp
lemma actual_pivotStep_kernel (M:Matrix I J K)(t k:I)(j:J)(h:M k j≠0)(v:J→K):
 pivotStep M t k j*ᵥv=0↔M*ᵥv=0:=by
 have H:swapRows M t k t j=M k j:=by simp [swapRows]
 unfold pivotStep
 rw [clearColumn_kernel,scaleRow_kernel _ _ _ (inv_ne_zero (H.symm ▸ h)),swapRows_kernel]
lemma actual_pivotStep_new_column (M:Matrix I J K)(t k:I)(j:J)(h:M k j≠0)(r:I):
 pivotStep M t k j r j=if r=t then 1 else 0:=by
 have H:swapRows M t k t j=M k j:=by simp [swapRows]
 have Ht:scaleRow (swapRows M t k) t ((swapRows M t k) t j)⁻¹ t j=1:=by
  simp [scaleRow,H,h]
 unfold pivotStep clearColumn
 split
 · simpa [*] using Ht
 · rw [Ht,mul_one,sub_self]
#print axioms actual_pivotStep_kernel
#print axioms actual_pivotStep_new_column
end RR1296D4B2ActualGaussianPivotStep
