
import D6FixedG78
import D6FixedOlder13419
namespace GammaActualFixedInfinityRows
open Polynomial GammaIntegralJetRows GammaFixedActualG2
variable {L : Type*} [Field L] [CharZero L] {ι : Type*} [Fintype ι]
theorem manifest_pack_coeff (ab : ι→ℕ×ℕ) (c : ι→L) (b k : ℕ) :
    (pack ab c b).coeff k=∑i,(if (ab i).2=b ∧ (ab i).1=k then c i else 0) := by
  unfold pack
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (ab i).2=b <;> simp [h,coeff_C_mul,coeff_X_pow,eq_comm]
theorem manifest_pack_degree (ab : ι→ℕ×ℕ) (c : ι→L) (n b : ℕ)
    (hd : ∀i,(ab i).1+2*(ab i).2≤n) : (pack ab c b).natDegree≤n-2*b := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [manifest_pack_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have h : ¬((ab i).2=b∧(ab i).1=j) := by
    intro h
    have H := hd i
    omega
  simp [h]
theorem actual_old_infinity_row (ab : ι→ℕ×ℕ) (c : ι→L) (u : L) (n row : ℕ)
    (hn : 6≤n) (hn' : n≤23) (hr : row<3)
    (hd : ∀i,(ab i).1+2*(ab i).2≤n) (hb : ∀i,(ab i).2≤2) :
    oldIntegralRow n row u (((pack ab c 0).reflect n).coeff row)
      (((pack ab c 1).reflect (n-2)).coeff row)
      (((pack ab c 2).reflect (n-4)).coeff row) =
      ∑i, if 23-((ab i).1+(23-n))-2*(ab i).2=row then
           c i*((2:L)^(ab i).1*32^(ab i).2)*(u/2)^(ab i).2 else 0 := by
  unfold oldIntegralRow
  simp only [coeff_reflect,revAt_le (show row≤n by omega),revAt_le (show row≤n-2 by omega),
    revAt_le (show row≤n-4 by omega),manifest_pack_coeff,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have H := hb i
  have H' := hd i
  interval_cases b : (ab i).2
  · by_cases e : (ab i).1=n-row
    · have f : 23-((ab i).1+(23-n))=row := by omega
      simp [b,e,f] <;> split <;> first | (exfalso; omega) | ring
    · have f : 23-((ab i).1+(23-n))≠row := by omega
      simp [b,e,f]
  · have e' : n-2-row=n-row-2 := by omega
    by_cases e : (ab i).1=n-row-2
    · have f : 23-((ab i).1+(23-n))-2=row := by omega
      simp [b,e,f,e'] <;> split <;> first | (exfalso; omega) | ring
    · have f : 23-((ab i).1+(23-n))-2≠row := by omega
      simp [b,e,f,e']
  · have e' : n-4-row=n-row-4 := by omega
    by_cases e : (ab i).1=n-row-4
    · have f : 23-((ab i).1+(23-n))-4=row := by omega
      simp [b,e,f,e'] <;> split <;> first | (exfalso; omega) | ring
    · have f : 23-((ab i).1+(23-n))-4≠row := by omega
      simp [b,e,f,e']
#print axioms GammaActualFixedInfinityRows.actual_old_infinity_row
#print axioms GammaActualFixedInfinityRows.manifest_pack_degree
end GammaActualFixedInfinityRows
