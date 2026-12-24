import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace D5FiveOpenRankBase
/-- Exact original A(t), main.tex 5277-5286. -/
def A {R:Type*}[Ring R](t:R):Fin 5→R:=![
 -1+17*t-75*t^2+96*t^3-93*t^4+36*t^5-4*t^6,
 9-29*t+53*t^2-106*t^3+110*t^4-48*t^5+8*t^6,
 -6+31*t-47*t^2+44*t^3+21*t^4-20*t^5+4*t^6,
 -8+19*t-18*t^2+47*t^3-52*t^4+12*t^5,
 10*t-27*t^2+45*t^3-82*t^4+44*t^5-8*t^6]
def L {R:Type*}[Ring R](mode:Fin 4)(v:Fin 5→R):R:=
  if mode=0 then v 0+v 1 else if mode=1 then v 2+v 3 else if mode=2 then v 1+v 2 else v 0+v 1+v 2+v 3
def col {R:Type*}[CommRing R](mode:Fin 4)(j:Fin 10)(t:R):R:=
  let i:Fin 5:=⟨j.val%5,Nat.mod_lt _ (by decide)⟩
  if j.val<5 then (A t i)^2 else A t i*L mode (A t)

theorem rank_from_integer_inverse {n:ℕ}(M J:Fin n→Fin n→ℤ)(D:ℤ)(HD:D≠0)
    (HJ:∀ i j,∑ k,J i k*M k j=if i=j then D else 0)
    (v:Fin n→ℚ)(H:∀ i,∑ j,(M i j:ℚ)*v j=0):∀ i,v i=0:=by
  intro i
  have HH:∑ k,(J i k:ℚ)*(∑ j,(M k j:ℚ)*v j)=0:=by simp [H]
  have E (j:Fin n):∑ k,(J i k:ℚ)*(M k j:ℚ)=if i=j then (D:ℚ) else 0:=by
    have H0:=congrArg (Int.castRingHom ℚ) (HJ i j)
    rw [map_sum] at H0
    by_cases h:i=j
    · simp [h,map_mul] at H0 ⊢
      exact H0
    · simp [h,map_mul] at H0 ⊢
      exact H0
  have G:∑ k,(J i k:ℚ)*(∑ j,(M k j:ℚ)*v j)=(D:ℚ)*v i:=by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j,(∑ k,(J i k:ℚ)*(M k j:ℚ))*v j:=by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ :=by simp_rw [E];simp [ite_mul,Finset.sum_ite_eq']
  rw [G] at HH
  exact (mul_eq_zero.mp HH).resolve_left (Int.cast_ne_zero.mpr HD)
#print axioms rank_from_integer_inverse
end D5FiveOpenRankBase
