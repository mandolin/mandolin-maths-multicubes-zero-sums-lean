import RR1296D3KummerBezoutCore
namespace RR1296D3KummerBezout

theorem mulCoef_zero (l r : List Nat) (n : Nat)
 (h : l.length+r.length ≤ n+1) : mulCoef l r n = 0 := by
 unfold mulCoef
 apply List.sum_eq_zero_iff_forall_eq_nat.mpr
 intro x hx
 obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
 have hj' := List.mem_range.mp hj
 by_cases hl : l.length ≤ j
 · have hz : coef l j = 0 := by simp [coef, List.getElem?_eq_none hl]
   rw [hz, Nat.zero_mul]
 · have hr : r.length ≤ n-j := by omega
   have hz : coef r (n-j) = 0 := by simp [coef, List.getElem?_eq_none hr]
   rw [hz, Nat.mul_zero]

theorem actual_all_coefficients (i n : Nat) (hi:i<8) :
  combination (entries[i]?.getD ⟨0,0,[],[],[],[]⟩) n = (if n=0 then 1 else 0) := by
  by_cases hn : n<10
  · exact eight_coefficients i n hi hn
  · have h := actual_degrees i hi
    dsimp only at h
    unfold combination
    rw [mulCoef_zero _ _ _ (by omega), mulCoef_zero _ _ _ (by omega)]
    have h0 : n ≠ 0 := by omega
    simp [h0]

#print axioms mulCoef_zero
#print axioms actual_all_coefficients
end RR1296D3KummerBezout

