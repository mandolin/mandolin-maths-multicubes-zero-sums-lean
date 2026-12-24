import RR1296D4B2ActualUpperTailRecovery
import Mathlib.Algebra.Polynomial.Roots
namespace RR1296D4B2ActualNineRootRemainder
open Polynomial RR1296D4B2ActualUpperTailRecovery
lemma nine_root_rem_zero {K:Type*}[Field K](D P:K[X])(hD:D.Monic)(hD9:D.natDegree=9)(a:Fin 9→K)(ha:Function.Injective a)
 (hDr:∀j,D.eval (a j)=0)(hPr:∀j,P.eval (a j)=0):P%ₘ D=0 := by
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ha
 · intro j;rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hDr,hPr,zero_mul,sub_zero]
 · rw [Fintype.card_fin,←hD9]
   exact natDegree_modByMonic_lt P hD (by intro e;rw [e,natDegree_one] at hD9;omega)
lemma actual_nine_root_rem_mod (q:ℕ)[Fact q.Prime](D P:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)(a:Fin 9→ZMod q)(ha:Function.Injective a)
 (hDr:∀j,(D.map (Int.castRingHom (ZMod q))).eval (a j)=0)(hPr:∀j,(P.map (Int.castRingHom (ZMod q))).eval (a j)=0):
 (P%ₘ D).map (Int.castRingHom (ZMod q))=0 := by
 rw [map_modByMonic _ hD]
 exact nine_root_rem_zero _ _ (hD.map _) (by rw [hD.natDegree_map,hD9]) a ha hDr hPr
lemma actual_nine_root_upper_tails (q:ℕ)[Fact q.Prime](D Y g a:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)(x:Fin 9→ZMod q)(hx:Function.Injective x)
 (hDr:∀j,(D.map (Int.castRingHom (ZMod q))).eval (x j)=0)
 (hY:∀j,(Y.map (Int.castRingHom (ZMod q))).eval (x j)=(g.map (Int.castRingHom (ZMod q))).eval (x j))
 (ha:∀j,(a.map (Int.castRingHom (ZMod q))).eval (x j)=0):
 ∃ Tg Ta:ℤ[X],Tg.natDegree<9 ∧ Ta.natDegree<9 ∧ g+(Y-g)%ₘ D+C (q:ℤ)*Tg=g ∧ a-a%ₘ D+C (q:ℤ)*Ta=a ∧ a%ₘ D=C (q:ℤ)*Ta:=by
 apply actual_upper_tails q D Y g a hD hD9
 · apply actual_nine_root_rem_mod q D (Y-g) hD hD9 x hx hDr
   intro j;rw [Polynomial.map_sub,eval_sub,hY,sub_self]
 · exact actual_nine_root_rem_mod q D a hD hD9 x hx hDr ha
#print axioms actual_nine_root_upper_tails
end RR1296D4B2ActualNineRootRemainder
