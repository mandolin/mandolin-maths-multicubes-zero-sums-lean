import RR1296D4B2ActualTensorSplit
import RR1296D4B2ActualBetaNorm
namespace RR1296D4B2ActualTensorBlockNorm
open RR1296D4B2ActualBinaryTensor RR1296D4B2ActualTensorSplit
open scoped BigOperators
variable {S : Type*} [CommRing S]
def fourMulTable (a b : Fin 4→S) (i j k : I) : S := ∏ l,mulTable (a l) (b l) (i l) (j l) (k l)
def fourMul (a b : Fin 4→S) (x y : I→S) (k : I) : S :=
  ∑ i : I,∑ j : I,x i*y j*fourMulTable a b i j k
theorem mulTable_zero (a b : S) (i j : Fin 3) : mulTable a b i j 0=if i=0 ∧ j=0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [mulTable]
theorem fourMulTable_zero (a b : Fin 4→S) (i j : I) : fourMulTable a b i j 0=if i=0 ∧ j=0 then 1 else 0 := by
  by_cases hi:i=0 <;> by_cases hj:j=0
  · subst i; subst j; simp [fourMulTable,mulTable_zero]
  all_goals
    rw [if_neg (by tauto),fourMulTable]
    have hex : ∃ l : Fin 4, ¬(i l=0 ∧ j l=0) := by
      by_contra! h
      have h1 : i=0 := funext fun l=>(h l).1
      have h2 : j=0 := funext fun l=>(h l).2
      tauto
    obtain ⟨l,hl⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp [mulTable_zero,hl]
theorem fourMul_zero (a b : Fin 4→S) (x y : I→S) : fourMul a b x y 0=x 0*y 0 := by
  classical
  unfold fourMul
  simp_rw [fourMulTable_zero,mul_ite,mul_one,mul_zero]
  simp only [ite_and]
  simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
/-- Multiplication by the actual beta=1+V(B-1) after fourfold projection. -/
noncomputable def betaAction (B : I→S) (x : I→S) : I→S := fun k=>x k+fourV k*((B 0-1)*x 0)
theorem betaAction_split (B x : I→S) :
    split (betaAction B x)=(B 0*x 0,(split x).2) := by
  ext
  · simp [split,betaAction,actual_fourV_zero];ring
  · simp [split,betaAction,actual_fourV_zero];ring
/-- If the actual tower is realized with the literal tensor multiplication table,
    this is its product action, no independent norm assumption is needed. -/
theorem betaAction_actual (a b : Fin 4→S) (B x : I→S) :
    betaAction B x = fun k=>x k+selected (fourMul a b (B- (fun i=>if i=0 then 1 else 0)) x) k := by
  funext k
  simp [betaAction,selected,fourMul_zero]
#print axioms fourMul_zero
#print axioms betaAction_split
#print axioms betaAction_actual
end RR1296D4B2ActualTensorBlockNorm


