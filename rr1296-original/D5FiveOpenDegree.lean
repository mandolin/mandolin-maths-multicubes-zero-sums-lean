import D5FiveOpenSecant
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.BigOperators
namespace D5FiveOpenDegree
open Polynomial D5FiveOpenSecant D5FiveOpenRankBase
noncomputable section
def normP (P:Fin 5→ℚ):ℚ[X]:=(L 0 (YP P))^3+(L 1 (YP P))^3+4*(YP P 4)^3
def guard (P:Fin 5→ℚ):ℚ[X]:=B AP (PP P)*L 0 (YP P)*L 1 (YP P)*L 2 (YP P)*L 3 (YP P)*normP P

theorem A_deg (i:Fin 5):(AP i).natDegree≤6:=by
  fin_cases i <;> simp [AP,A] <;> compute_degree!

theorem BAP_deg (P:Fin 5→ℚ):(B AP (PP P)).natDegree≤12:=by
  unfold B
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 (A_deg i)) (show (PP P i).natDegree≤0 by simp [PP])

theorem BPA_deg (P:Fin 5→ℚ):(B (PP P) AP).natDegree≤6:=by
  unfold B
  apply natDegree_sum_le_of_forall_le
  intro i _
  have E:((PP P i)^2).natDegree≤0:=by simp [PP,←map_pow]
  exact natDegree_mul_le_of_le E (A_deg i)

theorem YP_deg (P:Fin 5→ℚ)(i:Fin 5):(YP P i).natDegree≤12:=by
  unfold YP T
  have H1:(B AP (PP P)*PP P i).natDegree≤12:=natDegree_mul_le_of_le (BAP_deg P) (show (PP P i).natDegree≤0 by simp [PP])
  have H2:(B (PP P) AP*AP i).natDegree≤12:=natDegree_mul_le_of_le (BPA_deg P) (A_deg i)
  exact (natDegree_sub_le_of_le H1 H2).trans (by decide)

theorem L_deg (P:Fin 5→ℚ)(mode:Fin 4):(L mode (YP P)).natDegree≤12:=by
  have H:=YP_deg P
  fin_cases mode
  · change ((YP P 0)+(YP P 1)).natDegree≤12
    exact (natDegree_add_le_of_le (H 0) (H 1)).trans (by decide)
  · change ((YP P 2)+(YP P 3)).natDegree≤12
    exact (natDegree_add_le_of_le (H 2) (H 3)).trans (by decide)
  · change ((YP P 1)+(YP P 2)).natDegree≤12
    exact (natDegree_add_le_of_le (H 1) (H 2)).trans (by decide)
  · change ((YP P 0)+(YP P 1)+(YP P 2)+(YP P 3)).natDegree≤12
    have H01:((YP P 0)+(YP P 1)).natDegree≤12:=(natDegree_add_le_of_le (H 0) (H 1)).trans (by decide)
    have H012:((YP P 0)+(YP P 1)+(YP P 2)).natDegree≤12:=(natDegree_add_le_of_le H01 (H 2)).trans (by decide)
    exact (natDegree_add_le_of_le H012 (H 3)).trans (by decide)

theorem norm_deg (P:Fin 5→ℚ):(normP P).natDegree≤36:=by
  unfold normP
  have H0:((L 0 (YP P))^3).natDegree≤36:=natDegree_pow_le_of_le 3 (L_deg P 0)
  have H1:((L 1 (YP P))^3).natDegree≤36:=natDegree_pow_le_of_le 3 (L_deg P 1)
  have H2:((4:ℚ[X])*(YP P 4)^3).natDegree≤36:=natDegree_mul_le_of_le (by simp) (natDegree_pow_le_of_le 3 (YP_deg P 4))
  have H01:((L 0 (YP P))^3+(L 1 (YP P))^3).natDegree≤36:=(natDegree_add_le_of_le H0 H1).trans (by decide)
  exact (natDegree_add_le_of_le H01 H2).trans (by decide)

theorem guard_degree (P:Fin 5→ℚ):(guard P).natDegree≤96:=by
  unfold guard
  exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (BAP_deg P) (L_deg P 0)) (L_deg P 1)) (L_deg P 2)) (L_deg P 3)) (norm_deg P)

theorem choose_97 (P:Fin 5→ℚ)(hG:guard P≠0):∃ t:ℕ,t≤96∧(guard P).eval (t:ℚ)≠0:=by
  classical
  let S:Finset ℚ:=(Finset.range 97).map ⟨fun n:ℕ=>(n:ℚ),Nat.cast_injective⟩
  have hc:S.card=97:=by simp [S]
  by_contra! H
  have HS:S⊆(guard P).roots.toFinset:=by
    intro t ht
    obtain ⟨n,hn,rfl⟩:=Finset.mem_map.mp ht
    have hn':n≤96:=by have H:=Finset.mem_range.mp hn;omega
    exact Multiset.mem_toFinset.mpr ((mem_roots hG).mpr (H n hn'))
  have HH:=Finset.card_le_card HS
  have HC:((guard P).roots.toFinset).card≤96:=(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (guard_degree P))
  omega
#print axioms guard_degree
#print axioms choose_97
end
end D5FiveOpenDegree
