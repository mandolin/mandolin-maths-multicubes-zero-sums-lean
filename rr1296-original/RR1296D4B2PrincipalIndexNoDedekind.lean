import RR1296D4B2ActualPrimeIdealProduct
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Norm.Basic
namespace RR1296D4B2PrincipalIndexNoDedekind
open Polynomial RR1296D4B2ActualIdealIndex RR1296D4B2ActualPrimeIdealProduct
variable (R : Type*) [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
theorem principal_ideal_index_eq_norm (a : R) (hinj : Function.Injective (fun b : R=>a*b)) :
    Nat.card (R ⧸ Ideal.span ({a}:Set R))=(Algebra.norm ℤ a).natAbs := by
  let I := Ideal.span ({a}:Set R)
  let N : Submodule ℤ R := I.restrictScalars ℤ
  let L : R→ₗ[ℤ] N := (Algebra.lmul ℤ R a).codRestrict N (fun b=>Ideal.mem_span_singleton.mpr ⟨b,rfl⟩)
  have hb : Function.Bijective L := by
    constructor
    · intro x y h
      apply hinj
      exact congrArg Subtype.val h
    · intro b
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp b.property
      exact ⟨c,Subtype.ext hc.symm⟩
  let e := LinearEquiv.ofBijective L hb
  have E := Submodule.natAbs_det_equiv N e
  have HE : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : R→+N) = Algebra.lmul ℤ R a := by
    ext b
    rfl
  rw [HE] at E
  have hc : Nat.card (R ⧸ N)=Nat.card (R ⧸ I) := Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv ℤ (I:Submodule R R)).toEquiv
  rw [hc] at E
  simpa only [Algebra.norm_apply,I] using E.symm
variable {R}
theorem principal_nine_q_index_norm (f : ℤ[X]) [Module.Free ℤ (AdjoinRoot f)] [Module.Finite ℤ (AdjoinRoot f)]
    (n q : ℕ) [Fact q.Prime] (hn : 0<n) (t : ℤ) (s : Fin 9→ℤ)
    (hc : IsCoprime (n:ℤ) (q:ℤ)) (hs : Function.Injective (fun i=>(s i:ZMod q)))
    (ht : (n:ℤ)∣f.eval t) (hq : ∀ i, (q:ℤ)∣f.eval (s i))
    (a : AdjoinRoot f) (ha : Function.Injective (fun b : AdjoinRoot f=>a*b))
    (hprincipal : sourceIdeal f n t*∏ i : Fin 9,sourceIdeal f q (s i)=Ideal.span ({a}:Set (AdjoinRoot f))) :
    (Algebra.norm ℤ a).natAbs=n*q^9 := by
  have H := actual_ten_ideal_product_index f n q hn t s hc hs ht hq
  rw [hprincipal,principal_ideal_index_eq_norm (AdjoinRoot f) a ha] at H
  exact H
#print axioms principal_ideal_index_eq_norm
#print axioms principal_nine_q_index_norm
end RR1296D4B2PrincipalIndexNoDedekind

