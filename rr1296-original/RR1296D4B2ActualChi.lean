import RR1296D4B2ActualOldTrace
import RR1296D4B2ActualTensorBlockNorm
namespace RR1296D4B2ActualChi
open RR1296D4B2ActualBinaryTensor RR1296D4B2ActualTensorSplit RR1296D4B2ActualOldTrace
open scoped BigOperators
variable {K : Type*} [Field K]
/-- Actual fixed χ: 16 times constant old basis coefficient in h^4 slot. -/
def chi (x : I→Fin 16→Fin 6→K) : K := 16*x (fun _=>2) 0 0
def selectedFull (x : Fin 16→Fin 6→K) : I→Fin 16→Fin 6→K := fun j k l=>fourV j*x k l
theorem actual_fourV_top : fourV (R:=K) (fun _ : Fin 4=>(2:Fin 3))=1 := by simp [fourV,vCoeff]
theorem actual_chi_trace (E : Fin 16→Fin 6→K) (ds : Nat→K) (hds:ds 0=1) :
    6*chi (selectedFull E)=Matrix.trace (actualOldMat E ds) := by
  rw [actual_trace96 E ds hds]
  simp [chi,selectedFull,actual_fourV_top]
  ring
theorem actual_chi_degree_one (E : Fin 16→Fin 6→K) (ds : Nat→K) (hds:ds 0=1) (ht:Matrix.trace (actualOldMat E ds)=1) (h6:(6:K)≠0) :
    chi (selectedFull E)=1/6 ∧ chi (selectedFull E)≠0 := by
  have H:=actual_chi_trace E ds hds
  rw [ht] at H
  have E0 : chi (selectedFull E)=1/6 := by
    apply (eq_div_iff h6).2
    simpa [mul_comm] using H
  exact ⟨E0,E0 ▸ div_ne_zero one_ne_zero h6⟩
#print axioms actual_chi_trace
#print axioms actual_chi_degree_one
end RR1296D4B2ActualChi
