import RR1296D4B2ActualChi
namespace RR1296D4B2ActualDegreeOneTrace
open scoped BigOperators
open RR1296D4B2ActualOldTrace RR1296D4B2ActualChi
variable {K : Type*} [Field K]
/-- A degree-one factor idempotent has rank-one multiplication: the weights
    are evaluation of the original old basis elements at the same residue. -/
theorem actual_eps_trace (E : Fin 16→Fin 6→K) (ds : Nat→K)
    (ev : Fin 16×Fin 6→K)
    (hM : ∀ i j,actualOldMat E ds i j=E i.1 i.2*ev j)
    (hE : ∑ i : Fin 16×Fin 6,ev i*E i.1 i.2=1) : Matrix.trace (actualOldMat E ds)=1 := by
  unfold Matrix.trace Matrix.diag
  simp_rw [hM,mul_comm (E _ _) (ev _)]
  exact hE
theorem actual_eps_chi (E : Fin 16→Fin 6→K) (ds : Nat→K) (hds:ds 0=1)
    (ev : Fin 16×Fin 6→K)
    (hM : ∀ i j,actualOldMat E ds i j=E i.1 i.2*ev j)
    (hE : ∑ i : Fin 16×Fin 6,ev i*E i.1 i.2=1) (h6:(6:K)≠0) :
    chi (selectedFull E)=1/6 ∧ chi (selectedFull E)≠0 :=
  actual_chi_degree_one E ds hds (actual_eps_trace E ds ev hM hE) h6
#print axioms actual_eps_trace
#print axioms actual_eps_chi
end RR1296D4B2ActualDegreeOneTrace
