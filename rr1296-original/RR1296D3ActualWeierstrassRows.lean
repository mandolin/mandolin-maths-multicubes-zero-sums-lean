import RR1296D3ActualWeierstrassGeometry
namespace RR1296D3ActualWeierstrassRows
open Polynomial Multicubes RR1296D3ActualWeierstrassGeometry RR1296D3Bridge
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
def exponentSum (b : RRLabel) (j : Fin (rrColumnCount (rrN b))) :=
  (pickedMonomial b j).1+(pickedMonomial b j).2
noncomputable def weierResidue (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (r : Nat) :
    Polynomial K := ∑ j, if r=exponentSum b j%3 then
      (v j * 2^(exponentSum b j/3)) • (Polynomial.X^(3*(exponentSum b j/3)+(pickedMonomial b j).2))
    else 0
theorem weier_row_coeff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (g : Nat) (hg : g=2 ∨ g=3) (h : Nat) :
    (∑ j, rrChartEntry u i x y (rrN b) (g,h)
        ((rrMonomials (rrN b)).getD j.val (0,0))*v j)
      = ((weierResidue b v (h/2)) %ₘ weierD u i g).coeff (h%2) := by
  classical
  have hg9 : g<9 := by omega
  have hg1 : g≠1 := by omega
  unfold weierResidue
  change _ = ((Polynomial.modByMonicHom (weierD u i g)) (∑ j, _)).coeff _
  rw [map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  have H : rrChartEntry u i x y (rrN b) (g,h) ((rrMonomials (rrN b)).getD j.val (0,0)) =
      if h/2=exponentSum b j%3 then
       2^(exponentSum b j/3)*((Polynomial.X^(3*(exponentSum b j/3)+(pickedMonomial b j).2)) %ₘ
          weierD u i g).coeff (h%2) else 0 := by
    simp only [rrChartEntry,hg9,dif_pos,rrChartFixedEntry,hg1,if_false,rrFixedJet,hg,if_true,
      rrWeierstrassJet,exponentSum,pickedMonomial,weierD,center]
    rfl
  rw [H]
  by_cases he : h/2=exponentSum b j%3
  · rw [if_pos he,if_pos he,map_smul,Polynomial.modByMonicHom_apply,Polynomial.coeff_smul,smul_eq_mul]
    ring
  · rw [if_neg he,if_neg he,map_zero,Polynomial.coeff_zero,zero_mul]
theorem weier_value_grouped (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (s w : K) (hs : s^3=2*w^3) :
    (∑ j, v j*s^(pickedMonomial b j).1*(s*w)^(pickedMonomial b j).2) =
      ∑ r : Fin 3, s^r.val*(weierResidue b v r.val).eval w := by
  classical
  unfold weierResidue
  simp only [Polynomial.eval_finset_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let e : Fin 3 := ⟨exponentSum b j%3,by omega⟩
  rw [Finset.sum_eq_single e]
  · simp only [e,if_true,Polynomial.eval_smul,Polynomial.eval_pow,Polynomial.eval_X,smul_eq_mul]
    rw [show v j*s^(pickedMonomial b j).1*(s*w)^(pickedMonomial b j).2 =
      v j*(s^(pickedMonomial b j).1*(s*w)^(pickedMonomial b j).2) by ring,actual_monomial_reduce _ _ _ _ hs]
    unfold exponentSum
    ring
  · intro f _ hf
    have hne : f.val ≠ exponentSum b j%3 := fun H => hf (Fin.ext H)
    simp [hne]
  · simp
#print axioms weier_row_coeff
#print axioms weier_value_grouped
end RR1296D3ActualWeierstrassRows



