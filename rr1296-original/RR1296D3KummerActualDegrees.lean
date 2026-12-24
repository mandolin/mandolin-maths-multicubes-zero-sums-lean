import RR1296D3KummerFixedYAssembly
namespace RR1296D3KummerBezout
open Polynomial

theorem quarticLiteral_degree {K:Type*}[Field K] (u:K)(q:Nat) :
 (quarticLiteral u q).natDegree=4 := by
 unfold quarticLiteral
 set m:K:=if q=6 then 1 else -1
 apply natDegree_eq_of_le_of_coeff_ne_zero
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro n hn
   simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
   simp only [show n≠4 by omega,show n≠3 by omega,show n≠2 by omega,show n≠1 by omega,show n≠0 by omega,if_false,add_zero]
 · simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
   simp

theorem d0_degree {K:Type*}[Field K] : (dLiteral (R:=K) 0).natDegree=3 := by
 change (X^3+C (55426:K)).natDegree=3
 apply natDegree_eq_of_le_of_coeff_ne_zero
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro n hn
   rw [coeff_add,coeff_X_pow,coeff_C]
   simp only [show n≠3 by omega,show n≠0 by omega,if_false,add_zero]
 · rw [coeff_add,coeff_X_pow,coeff_C]; simp

theorem d1_degree {K:Type*}[Field K][CharZero K] : (dLiteral (R:=K) 1).natDegree=3 := by
 change (C (36591:K)*X^3+1).natDegree=3
 apply natDegree_eq_of_le_of_coeff_ne_zero
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro n hn
   rw [coeff_add,coeff_C_mul_X_pow,coeff_one]
   simp only [show n≠3 by omega,show n≠0 by omega,if_false,add_zero]
 · rw [coeff_add,coeff_C_mul_X_pow,coeff_one]
   norm_num

theorem d2_degree {K:Type*}[Field K] : (dLiteral (R:=K) 2).natDegree=6 := by
 change (X^6+C ((2:K)*33476)*X^3+1).natDegree=6
 apply natDegree_eq_of_le_of_coeff_ne_zero
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro n hn
   simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_one]
   simp only [show n≠6 by omega,show n≠3 by omega,show n≠0 by omega,if_false,add_zero]
 · simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_one]; simp

theorem d3_degree {K:Type*}[Field K][CharZero K] : (dLiteral (R:=K) 3).natDegree=6 := by
 change (C ((2:K)+848)*X^6+C ((2:K)-848)).natDegree=6
 apply natDegree_eq_of_le_of_coeff_ne_zero
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro n hn
   rw [coeff_add,coeff_C_mul_X_pow,coeff_C]
   simp only [show n≠6 by omega,show n≠0 by omega,if_false,add_zero]
 · rw [coeff_add,coeff_C_mul_X_pow,coeff_C]
   norm_num

theorem actual_d_degree {K:Type*}[Field K][CharZero K](i:Nat)(hi:i<8):
 let c:=entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 (dLiteral (R:=K) c.fibre).natDegree=dd i := by
 have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
 rcases h with h|h|h|h|h|h|h|h
 · subst i; exact d0_degree
 · subst i; exact d0_degree
 · subst i; exact d1_degree
 · subst i; exact d1_degree
 · subst i; exact d2_degree
 · subst i; exact d2_degree
 · subst i; exact d3_degree
 · subst i; exact d3_degree

theorem actual_fixedY_guard_default [Fact (Nat.Prime 100049)]
 {R K:Type*}[CommRing R][Field K][CharZero K]
 (f:R→+*K)(g:R→+*F)(hf:Function.Injective f)
 (u:R)(hu:g u=42704)
 (i:Nat)(hi:i<8) :
 let c:=entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 (dLiteral (R:=K) c.fibre).resultant (quarticLiteral (f u) c.fixed)≠0 := by
 dsimp only
 have hd:=actual_d_degree (K:=K) i hi
 dsimp only at hd
 rw [hd,quarticLiteral_degree]
 exact actual_fixedY_literal_guards f g hf u hu (by norm_num) i hi

#print axioms quarticLiteral_degree
#print axioms d0_degree
#print axioms d1_degree
#print axioms d2_degree
#print axioms d3_degree
#print axioms actual_d_degree
#print axioms actual_fixedY_guard_default
end RR1296D3KummerBezout

