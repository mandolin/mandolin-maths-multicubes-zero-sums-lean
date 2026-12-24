import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Field.Basic
namespace D5CommonScale
/-- The fixed points of the sign involution in the actual two-coordinate
    presentation are scalar. Applies to a quadratic field or split
    algebra when written in the 1,j basis and 2 is invertible. -/
theorem fixed_quadratic_basis {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (z : K × K) (h : (z.1,-z.2)=z) :
    z.2=0 := by
  have hn : -z.2=z.2 := congrArg Prod.snd h
  have he : z.2+z.2=0 := neg_eq_iff_add_eq_zero.mp hn
  have H : (2:K)*z.2=0 := by rw [two_mul,he]
  exact (mul_eq_zero.mp H).resolve_left h2

variable {P L : Type*} [DecidableEq P] [CommGroup L]

/-- Finite product R over the prescribed places; no fresh choice of
    R for each local witness. -/
def commonScale (u : P → L) (e : P → ℕ) : List P → L
  | [] => 1
  | q::qs => (u q)^e q*commonScale u e qs

theorem valuation_pow (v : L → ℤ)
    (h1 : v 1=0) (hm : ∀ a b, v (a*b)=v a+v b)
    (a : L) (n : ℕ) : v (a^n)=(n:ℤ)*v a := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ,hm,ih]
    simp [Int.natCast_succ, Int.add_mul]

/-- The ordinary p-adic valuations of rational prime scalars have
    exactly the Kronecker values assumed here. The resulting single
    product consequently has precisely the required valuation at every
    listed place, and zero at every omitted one. -/
theorem commonScale_valuation
    (v : P → L → ℤ) (u : P → L) (e : P → ℕ) (ps : List P)
    (h1 : ∀ p, v p 1=0)
    (hm : ∀ p a b, v p (a*b)=v p a+v p b)
    (hu : ∀ p q, v p (u q)=if p=q then 1 else 0)
    (hn : ps.Nodup) (p : P) :
    v p (commonScale u e ps)=if p∈ps then (e p : ℤ) else 0 := by
  induction ps with
  | nil => simp [commonScale,h1]
  | cons q qs ih =>
    obtain ⟨hqa,hqN⟩ := List.nodup_cons.mp hn
    rw [commonScale,hm,valuation_pow (v p) (h1 p) (hm p),hu,ih hqN]
    by_cases hqp : p=q
    · subst q
      simp [hqa]
    · simp [hqp, List.mem_cons]

theorem valuation_div
    (v : L → ℤ) (hm : ∀ a b, v (a*b)=v a+v b)
    (a b : L) : v (a/b)=v a-v b := by
  have H := hm (a/b) b
  rw [div_mul_cancel] at H
  omega

/-- One R simultaneously makes every selected local common multiplier
    s_p/R valuation-zero. The local s field can vary with p; for the
    actual application the comparison is in the same multiplicative
    group through the prescribed local scalar map. -/
theorem all_selected_unit_scale
    (v : P → L → ℤ) (u s : P → L) (e : P → ℕ) (ps : List P)
    (h1 : ∀ p, v p 1=0)
    (hm : ∀ p a b, v p (a*b)=v p a+v p b)
    (hu : ∀ p q, v p (u q)=if p=q then 1 else 0)
    (hn : ps.Nodup) (hs : ∀ p, p∈ps → v p (s p)=(e p:ℤ)) :
    ∃ R : L, (∀ p, p∈ps → v p (s p/R)=0) ∧
      (∀ p, p∉ps → v p R=0) := by
  refine ⟨commonScale u e ps, ?_, ?_⟩
  · intro p hp
    rw [valuation_div (v p) (hm p), commonScale_valuation v u e ps h1 hm hu hn p,
      if_pos hp, hs p hp, Int.sub_self]
  · intro p hp
    rw [commonScale_valuation v u e ps h1 hm hu hn p, if_neg hp]

/-- The actual place-dependent version: R is a single element of the
    global scalar group L, whereas each s_p belongs to its own local
    group F p. The scalar homomorphisms embed the chosen R at each place. -/
theorem all_selected_local_unit_scale
    {F : P → Type*} [∀ p, CommGroup (F p)]
    (emb : ∀ p, L →* F p) (v : ∀ p, F p → ℤ)
    (u : P → L) (s : ∀ p, F p) (e : P → ℕ) (ps : List P)
    (h1 : ∀ p, v p 1=0)
    (hm : ∀ p a b, v p (a*b)=v p a+v p b)
    (hu : ∀ p q, v p (emb p (u q))=if p=q then 1 else 0)
    (hn : ps.Nodup) (hs : ∀ p, p∈ps → v p (s p)=(e p:ℤ)) :
    ∃ R : L, (∀ p, p∈ps → v p (s p/emb p R)=0) ∧
      (∀ p, p∉ps → v p (emb p R)=0) := by
  let V : P → L → ℤ := fun p z => v p (emb p z)
  have H1 : ∀ p, V p 1=0 := by
    intro p
    simp [V,h1]
  have Hm : ∀ p a b, V p (a*b)=V p a+V p b := by
    intro p a b
    simp [V, map_mul, hm]
  have Hv (p : P) : v p (emb p (commonScale u e ps)) =
      if p∈ps then (e p : ℤ) else 0 :=
    commonScale_valuation V u e ps H1 Hm hu hn p
  refine ⟨commonScale u e ps, ?_, ?_⟩
  · intro p hp
    rw [valuation_div (v p) (hm p), Hv, if_pos hp, hs p hp, Int.sub_self]
  · intro p hp
    rw [Hv, if_neg hp]

#print axioms all_selected_local_unit_scale
#print axioms fixed_quadratic_basis
#print axioms commonScale_valuation
#print axioms all_selected_unit_scale
end D5CommonScale
