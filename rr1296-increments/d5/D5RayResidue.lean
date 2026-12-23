import D5RayOrbitProof
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Frobenius
namespace D5RayResidue
open D5RayOrbit D5RaySigned Polynomial
variable {F K:Type*} [Field F] [Fintype F] [Field K]

/-- Every root of X^card(F)-X in an extension is the image of
    an element of F. This uses the actual complete finite-field root set,
    not a heuristic root-count. -/
theorem finite_pow_fixed_descends (φ:F→+*K)(b:K)
    (hb:b^(Fintype.card F)=b) : ∃a:F,φ a=b := by
  classical
  let P:F[X]:=X^(Fintype.card F)-X
  have hR:P.roots=(Finset.univ:Finset F).val := FiniteField.roots_X_pow_card_sub_X F
  have hdeg:P.natDegree=Fintype.card F := FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card
  have hc:P.roots.card=P.natDegree := by rw [hR,hdeg]; simp
  have Hmap:=Polynomial.roots_map_of_injective_of_card_eq_natDegree (f:=φ) φ.injective hc
  have hm0:P.map φ≠0 := by
    simpa [P] using (FiniteField.X_pow_card_sub_X_ne_zero K (p:=Fintype.card F) Fintype.one_lt_card)
  have hm:b∈(P.map φ).roots := by
    apply (Polynomial.mem_roots hm0).mpr
    rw [Polynomial.IsRoot.def]
    simp [P,hb]
  rw [←Hmap] at hm
  obtain ⟨a,_,ha⟩:=Multiset.mem_map.mp hm
  exact ⟨a,ha⟩

variable (p:Nat) [ExpChar K p]
theorem iterHom_frobenius (x:K)(n:Nat):
    iterHom (frobenius K p) n x=x^(p^n) := by
  induction n with
  | zero=>simp [iterHom]
  | succ n ih =>
    simp only [iterHom,RingHom.comp_apply,ih,frobenius_def,pow_succ,pow_mul]

/-- Actual local descent: if the prescribed signed Frobenius
    action is admissible, a square root of an orbit value exists
    in the original finite residue field of the orbit's degree. -/
theorem admissible_square_in_original_field
    (a b:Fin 3→K)(g:G)(hg:admissible g)
    (hb:∀i,b i^2=a i)
    (h:∀i,frobenius K p (b i)=signedValue b (pos g i) (sign g i))
    (i:Fin 3)(φ:F→+*K)(a0:F)
    (hcard:Fintype.card F=p^(orbitLen g i))(ha:φ a0=a i):
    ∃y:F,y^2=a0 := by
  have H:=admissible_fixed_root (frobenius K p) b g hg h i
  rw [iterHom_frobenius] at H
  obtain ⟨y,hy⟩:=finite_pow_fixed_descends φ (b i) (by rw [hcard]; exact H)
  refine ⟨y,φ.injective ?_⟩
  rw [map_pow,hy,hb i,ha]

#print axioms finite_pow_fixed_descends
#print axioms iterHom_frobenius
#print axioms admissible_square_in_original_field
end D5RayResidue
