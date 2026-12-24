import RR1296D4B2ActualQuotientBasis
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace RR1296D4B2ActualIdealQuotient
open Module RR1296D4B2ActualQuotientBasis
variable {O:Type*}[CommRing O]
def qIdeal (q:ℕ):Ideal O := Ideal.span ({(q:O)}:Set O)
abbrev qRing (q:ℕ) := O ⧸ qIdeal (O:=O) q
lemma mk_kernel (q:ℕ)(x:O):Ideal.Quotient.mk (qIdeal (O:=O) q) x=0↔∃ y:O,x=(q:O)*y := by
 rw [Ideal.Quotient.eq_zero_iff_mem,qIdeal,Ideal.mem_span_singleton]
 rfl
lemma qRing_q_zero (q:ℕ): (q:qRing (O:=O) q)=0 := by
 rw [←map_natCast (Ideal.Quotient.mk (qIdeal (O:=O) q)),mk_kernel]
 exact ⟨1,by simp⟩
lemma qRing_char (q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=O) q)]:CharP (qRing (O:=O) q) q:=
 (CharP.charP_iff_prime_eq_zero (Fact.out : q.Prime)).mpr (qRing_q_zero (O:=O) q)
noncomputable def qRingAlgebra (q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=O) q)] : Algebra (ZMod q) (qRing (O:=O) q) := by
 letI:=qRing_char (O:=O) q
 exact (ZMod.castHom (dvd_refl q) (qRing (O:=O) q)).toAlgebra
noncomputable def qRingBasis {ι:Type*}[Fintype ι][DecidableEq ι](q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=O) q)](B:Basis ι ℤ O) := by
 letI:=qRingAlgebra (O:=O) q
 exact reducedBasis q B (Ideal.Quotient.mk (qIdeal (O:=O) q)) Ideal.Quotient.mk_surjective (mk_kernel q)
lemma qRingBasis_apply {ι:Type*}[Fintype ι][DecidableEq ι](q:ℕ)[Fact q.Prime][Nontrivial (qRing (O:=O) q)](B:Basis ι ℤ O)(i:ι):qRingBasis q B i=Ideal.Quotient.mk (qIdeal (O:=O) q) (B i) := by
 letI:=qRingAlgebra (O:=O) q
 exact reducedBasis_apply q B _ _ _ i
#print axioms qRingBasis
#print axioms qRingBasis_apply
end RR1296D4B2ActualIdealQuotient
