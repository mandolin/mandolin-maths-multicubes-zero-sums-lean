import RR1296D4B2ActualCenteredOrderBasis
import RR1296D4B2ActualNuRow
namespace RR1296D4B2ActualCenteredTrace
open AtlasMaskTensor AtlasIntegralBasis RR1296D4B2ActualCenteredOrderBasis RR1296D4B2ActualNuRow D6Tag1DnormActual Matrix
open scoped BigOperators
abbrev fits (a j:Fin 16):Prop := ∀ i:Fin 4,bit a i=1→bit j i=1
lemma cell_diag (s:ℤ)(a j:Fin 2): C s a j j=if a=1→j=1 then 1 else 0 := by fin_cases a <;> fin_cases j <;> simp [C]
lemma multiC_diag (s:Fin 4→ℤ)(a j:Fin 16):multiC s (bit a) (bit j) (bit j)=(if fits a j then 1 else 0) := by
  unfold multiC
  simp_rw [cell_diag]
  by_cases h:∀i:Fin 4,bit a i=1→bit j i=1
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i _=>if_pos (h i))
  · obtain ⟨i,hi⟩:=not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
lemma fits_count (a:Fin 16): (Finset.univ.filter (fits a)).card=w16 a := by revert a; decide +kernel
lemma newMul_zero_right (a:Fin 6→ℤ):newMul a 0=0 := by funext i;fin_cases i <;> simp [newMul]
lemma newMul_trace_local (a:Fin 6→ℤ):∑ i:Fin 6,newMul a (Pi.single i 1) i=6*(a 0-a 3) := by
  simp [Fin.sum_univ_succ,newMul,Pi.single_apply];ring
lemma centerMat_diag (s:Fin 4→ℤ)(A:TapeInt)(j:Fin 16)(l:Fin 6):
 centerMat s A (j,l) (j,l)=∑ a:Fin 16,(if fits a j then 1 else 0)*newMul (A a) (Pi.single l 1) l := by
  unfold centerMat centerConvInt
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro a _
  rw [Finset.sum_eq_single j]
  · rw [multiC_diag]
    congr 2
    funext i
    simp [centerUnit,Pi.single_apply,eq_comm]
  · intro b _ hb
    have E:centerUnit (j,l) b=0 := by funext i; simp [centerUnit,hb]
    simp [E,newMul_zero_right]
  · simp
lemma actual_center_trace (s:Fin 4→ℤ)(A:TapeInt):Matrix.trace (centerMat s A)=6*chi16 A := by
  unfold Matrix.trace Matrix.diag
  simp only [Fintype.sum_prod_type,centerMat_diag]
  -- exchange summation over l and a, then over j and a
  calc
    _ = ∑ j:Fin 16,∑ a:Fin 16,∑ l:Fin 6,(if fits a j then 1 else 0)*newMul (A a) (Pi.single l 1) l := by
      apply Finset.sum_congr rfl;intro j _;rw [Finset.sum_comm]
    _ = ∑ a:Fin 16,∑ j:Fin 16,(if fits a j then 1 else 0)* (6*(A a 0-A a 3)) := by
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum,newMul_trace_local]
    _ = _ := by
      unfold chi16
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a _
      rw [←Finset.sum_mul]
      have H:(∑ j:Fin 16,if fits a j then (1:ℤ) else 0)=(w16 a:ℤ) := by
        rw [←Finset.sum_filter];simp [fits_count]
      rw [H];ring
#print axioms newMul_trace_local
#print axioms actual_center_trace
end RR1296D4B2ActualCenteredTrace


