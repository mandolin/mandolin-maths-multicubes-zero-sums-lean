import D5CommonScale
import D5PhaseScaleInverse
namespace D5ActualCommonScale
open D5CommonScale

abbrev PrimePlace:Type:={p:ℕ // p.Prime}
instance (p:PrimePlace):Fact p.val.Prime:=⟨p.property⟩
abbrev LF (p:PrimePlace):Type:=ℚ_[p.val]
abbrev LU (p:PrimePlace):Type:=(LF p)ˣ

noncomputable def emb (p:PrimePlace):ℚˣ→*LU p:=
  Units.map (Rat.castHom (LF p)).toMonoidHom
noncomputable def primeScalar (p:PrimePlace):ℚˣ:=
  Units.mk0 (p.val:ℚ) (by exact_mod_cast p.property.ne_zero)
noncomputable def v (p:PrimePlace)(x:LU p):ℤ:=Padic.valuation (x:LF p)

theorem vprime (p q:PrimePlace):
    v p (emb p (primeScalar q))=if p=q then 1 else 0:=by
  classical
  change Padic.valuation (((q.val:ℚ):LF p))=_
  rw [Rat.cast_natCast,Padic.valuation_natCast]
  by_cases h:p=q
  · subst q
    rw [if_pos rfl,padicValNat_self]
    rfl
  · rw [if_neg h,padicValNat_primes (fun H=>h (Subtype.ext H))]
    rfl

theorem v_one (p:PrimePlace):v p 1=0:=Padic.valuation_one

theorem v_mul (p:PrimePlace)(x y:LU p):v p (x*y)=v p x+v p y:=
  Padic.valuation_mul (Units.ne_zero x) (Units.ne_zero y)

/-- Actual rational prime-power product (same R in every Q_p), using
    earlier verified D5CommonScale place-dependent theorem. Each local
    comparison is an actual PadicInt unit, not an abstract val=0 flag. -/
theorem actual_common_scale (ps:List PrimePlace)(hn:ps.Nodup)(s:∀ p,LU p)
    (hs:∀ p,p∈ps→0≤v p (s p)):
    ∃ R:ℚˣ,
      (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,((u:ℤ_[p.val]):LF p)=((s p / emb p R:LU p):LF p)) ∧
      (∀ p,p∉ps→v p (emb p R)=0):=by
  let e:PrimePlace→ℕ:=fun p=>Int.toNat (v p (s p))
  have he:∀ p,p∈ps→v p (s p)=(e p:ℤ):=by
    intro p hp
    exact (Int.toNat_of_nonneg (hs p hp)).symm
  obtain ⟨R,hR,hOut⟩:=all_selected_local_unit_scale emb v primeScalar s e ps v_one v_mul vprime hn he
  refine ⟨R,?_,hOut⟩
  intro p hp
  let x:LF p:=((s p/emb p R:LU p):LF p)
  have hx:x≠0:=Units.ne_zero _
  have hv:x.valuation=0:=hR p hp
  have hnorm:‖x‖=1:=by rw [Padic.norm_eq_zpow_neg_valuation hx,hv,neg_zero,zpow_zero]
  exact ⟨PadicInt.mkUnits hnorm,PadicInt.mkUnits_eq hnorm⟩

#print axioms vprime
#print axioms actual_common_scale
end D5ActualCommonScale
