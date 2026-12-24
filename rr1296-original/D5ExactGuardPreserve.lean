import D5HasseSeedCoeffs
namespace D5ExactGuardPreserve
open D5ActualCommonScale D5LocalPhaseFamily D5OuterResidueFamily

variable {p:ℕ}[Fact p.Prime]
/-- Every actual nonzero integral local value has a finite certificate
    of nonvanishing at valuation+1 (not testing bounded values). -/
theorem residue_nonzero_at_val (a:ℤ_[p])(ha:a≠0):
    PadicInt.toZModPow (a.valuation+1) a≠0:=by
  intro h
  have H:a∈RingHom.ker (PadicInt.toZModPow (a.valuation+1)):=h
  rw [PadicInt.ker_toZModPow,PadicInt.mem_span_pow_iff_le_valuation a ha] at H
  omega

/-- Full precision selected-unit congruence preserves the two actual
    quadratic guard values under the same square unit multiplier. -/
theorem guards_residue (A:ℤ_[p])(x y:Fin 8→ℤ_[p])(u:ℤ_[p]ˣ)(n:ℕ)
    (h:∀ i,PadicInt.toZModPow n (y i)=PadicInt.toZModPow n ((u:ℤ_[p])*x i)):
    PadicInt.toZModPow n (y 2*y 4-y 5*y 1)=
      (PadicInt.toZModPow n (u:ℤ_[p]))^2*PadicInt.toZModPow n (x 2*x 4-x 5*x 1) ∧
    PadicInt.toZModPow n ((y 6)^2+A*(y 7)^2)=
      (PadicInt.toZModPow n (u:ℤ_[p]))^2*PadicInt.toZModPow n ((x 6)^2+A*(x 7)^2):=
  homogeneous_guards (PadicInt.toZModPow n) A (u:ℤ_[p]) x y h

theorem guards_nonzero (A:ℤ_[p])(x y:Fin 8→ℤ_[p])(u:ℤ_[p]ˣ)(n:ℕ)
    (h:∀ i,PadicInt.toZModPow n (y i)=PadicInt.toZModPow n ((u:ℤ_[p])*x i))
    (hd:PadicInt.toZModPow n (x 2*x 4-x 5*x 1)≠0)
    (hm:PadicInt.toZModPow n ((x 6)^2+A*(x 7)^2)≠0):
    PadicInt.toZModPow n (y 2*y 4-y 5*y 1)≠0 ∧
    PadicInt.toZModPow n ((y 6)^2+A*(y 7)^2)≠0:=by
  obtain ⟨h1,h2⟩:=guards_residue A x y u n h
  have H:IsUnit (PadicInt.toZModPow n (u:ℤ_[p])):=u.isUnit.map (PadicInt.toZModPow n)
  constructor
  · rw [h1]
    intro E
    apply hd
    exact (H.pow 2).mul_left_cancel (E.trans (mul_zero _).symm)
  · rw [h2]
    intro E
    apply hm
    exact (H.pow 2).mul_left_cancel (E.trans (mul_zero _).symm)

#print axioms residue_nonzero_at_val
#print axioms guards_residue
#print axioms guards_nonzero
end D5ExactGuardPreserve

