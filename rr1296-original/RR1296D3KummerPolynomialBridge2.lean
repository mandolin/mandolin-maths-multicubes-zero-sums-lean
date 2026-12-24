import RR1296D3KummerBezoutCastFinal
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.NatAntidiagonal
namespace RR1296D3KummerBezout
open Polynomial
open scoped BigOperators

noncomputable def listPoly {R : Type*} [Semiring R] : List Nat → R[X]
| [] => 0
| a::l => C (a:R) + X * listPoly l

theorem coeff_listPoly {R : Type*} [Semiring R] (l : List Nat) (n : Nat) :
 (listPoly (R:=R) l).coeff n = (coef l n : R) := by
 induction l generalizing n with
 | nil => simp [listPoly,coef]
 | cons a l ih =>
   cases n with
   | zero => simp [listPoly,coef]
   | succ n => simp [listPoly,coef,ih n]

theorem range_list_sum {R : Type*} [AddCommMonoid R] (f : Nat → R) (n : Nat) :
 ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
 induction n with
 | zero => simp
 | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

theorem coeff_mul_listPoly {R : Type} [Semiring R] (a b : List Nat) (n : Nat) :
 ((listPoly (R:=R) a)*(listPoly b)).coeff n =
 mappedMulCoef (fun j : Nat => (j:R)) a b n := by
 rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
   (fun x => (listPoly (R:=R) a).coeff x.1 * (listPoly (R:=R) b).coeff x.2) n]
 simp only [coeff_listPoly]
 unfold mappedMulCoef
 rw [range_list_sum]

abbrev F := ZMod 100049
theorem actual_Bezout_polynomial (i : Nat) (hi:i<8) :
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 listPoly (R:=F) c.a * listPoly c.d + listPoly c.b * listPoly c.q = 1 := by
 dsimp only
 ext n
 rw [Polynomial.coeff_add,coeff_mul_listPoly,coeff_mul_listPoly]
 have h := actual_Bezout_coefficient_cast
  (fun j : Nat => (j:F))
  Nat.cast_zero (fun a b => Nat.cast_add a b) (fun a b => Nat.cast_mul a b)
  zero_mul add_zero i n hi (ZMod.natCast_self 100049)
 simpa [Polynomial.coeff_one] using h

theorem actual_polys_coprime (i : Nat) (hi:i<8) :
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 IsCoprime (listPoly (R:=F) c.d) (listPoly c.q) := by
 dsimp only
 exact ⟨listPoly _,listPoly _,actual_Bezout_polynomial i hi⟩

theorem actual_resultant_nonzero [Fact (Nat.Prime 100049)] (i : Nat) (hi:i<8) :
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 Polynomial.resultant (listPoly (R:=F) c.d) (listPoly c.q) ≠ 0 :=
 Polynomial.resultant_ne_zero _ _ (actual_polys_coprime i hi)

#print axioms coeff_listPoly
#print axioms range_list_sum
#print axioms coeff_mul_listPoly
#print axioms actual_Bezout_polynomial
#print axioms actual_polys_coprime
#print axioms actual_resultant_nonzero
end RR1296D3KummerBezout

