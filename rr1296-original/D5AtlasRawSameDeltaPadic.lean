import D5AtlasRawSameDeltaNorm
import D5ActualPadicCRT
namespace D5AtlasRawSameDeltaPadic
open D5ActualCommonScale D5AtlasRawSameDeltaSeven
theorem preserve_phase_box (p:PrimePlace)(n L:ℕ)(hL:p.val^n∣L)(a z:Fin 8→ℤ)
    (hRes:∀ i,(z i:ZMod L)=(a i:ZMod L))
    (u:ℤ_[p.val]ˣ)(loc:Fin 8→ℤ_[p.val])
    (hAt:∀ i,PadicInt.toZModPow n (a i:ℤ_[p.val])=PadicInt.toZModPow n ((u:ℤ_[p.val])*loc i)):
    ∀ i,PadicInt.toZModPow n (z i:ℤ_[p.val])=PadicInt.toZModPow n ((u:ℤ_[p.val])*loc i):=by
  intro i
  rw [←hAt i,map_intCast,map_intCast]
  exact reduce_modulus _ _ hL _ _ (hRes i)
/-- One common composite L transports the full family of local phase
residues, with the original local unit u unchanged at each place. -/
theorem preserve_all_phase_boxes (ps:List PrimePlace)(n:PrimePlace→ℕ)(L:ℕ)
    (hL:∀ p,p∈ps→p.val^n p∣L)(a z:Fin 8→ℤ)
    (hRes:∀ i,(z i:ZMod L)=(a i:ZMod L))
    (loc:∀ p:PrimePlace,Fin 8→ℤ_[p.val])
    (hAt:∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,∀ i,PadicInt.toZModPow (n p) (a i:ℤ_[p.val])=PadicInt.toZModPow (n p) ((u:ℤ_[p.val])*loc p i)):
    ∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,∀ i,PadicInt.toZModPow (n p) (z i:ℤ_[p.val])=PadicInt.toZModPow (n p) ((u:ℤ_[p.val])*loc p i):=by
  intro p hp
  obtain ⟨u,H⟩:=hAt p hp
  exact ⟨u,preserve_phase_box p (n p) L (hL p hp) a z hRes u (loc p) H⟩
#print axioms preserve_phase_box
#print axioms preserve_all_phase_boxes
end D5AtlasRawSameDeltaPadic

