import D5ActualCommonScale
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Padics.RingHoms
namespace D5ActualPadicCRT
open D5ActualCommonScale

theorem member_dvd_prod {a:ℕ}(L:List ℕ)(ha:a∈L): a∣L.prod := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp ha with h|h
    · subst b
      exact dvd_mul_right _ _
    · exact dvd_trans (ih h) (dvd_mul_left _ _)

theorem coprime_moduli (e:PrimePlace→ℕ)(p q:PrimePlace)(h:p≠q):
    Nat.Coprime (p.val^e p) (q.val^e q):=
  Nat.coprime_pow_primes _ _ p.property q.property (fun H=>h (Subtype.ext H))

/-- One ordinary natural residue for all selected distinct actual prime places. -/
theorem crt_places (ps:List PrimePlace)(hn:ps.Nodup)(e r:PrimePlace→ℕ):
    ∃ z:ℕ,∀ p,p∈ps→z ≡ r p [MOD p.val^e p]:=by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    have hh := List.nodup_cons.mp hn
    obtain ⟨z,hz⟩:=ih hh.2
    let m:ℕ := (ps.map (fun q=>q.val^e q)).prod
    have hc:Nat.Coprime (p.val^e p) m:=by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro n hn
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hn
      exact coprime_moduli e p q (fun H=>hh.1 (H ▸ hq))
    let a:=Nat.chineseRemainder hc (r p) z
    refine ⟨a.val,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with h|h
    · subst q
      exact a.property.1
    · exact (a.property.2.of_dvd (member_dvd_prod _ (List.mem_map.mpr ⟨q,h,rfl⟩))).trans (hz q h)

theorem selected_modulus_dvd (ps:List PrimePlace)(e:PrimePlace→ℕ)(p:PrimePlace)(hp:p∈ps):
    p.val^e p ∣ (ps.map (fun q=>q.val^e q)).prod :=
  member_dvd_prod _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

/-- The six actual p-adic integer coordinates arise simultaneously from
    one ordinary integer vector. Every translate by the same product
    of prime powers retains ALL prescribed residues. -/
theorem actual_six_ET_CRT (ps:List PrimePlace)(hn:ps.Nodup)(e:PrimePlace→ℕ)
    (d:∀ p,Fin 6→ℤ_[p.val]):
    ∃ x:Fin 6→ℤ,∀ y:Fin 6→ℤ,∀ p,p∈ps→∀ i:Fin 6,
      PadicInt.toZModPow (e p)
        ((x i + ((ps.map (fun q=>q.val^e q)).prod:ℤ) * y i :ℤ):ℤ_[p.val]) =
      PadicInt.toZModPow (e p) (d p i):=by
  classical
  have h:∀ i:Fin 6,∃ z:ℕ,∀ p,p∈ps→z ≡ (PadicInt.toZModPow (e p) (d p i)).val [MOD p.val^e p]:=
    fun i=>crt_places ps hn e (fun p=>(PadicInt.toZModPow (e p) (d p i)).val)
  choose x hx using h
  refine ⟨fun i=>(x i:ℤ),?_⟩
  intro y p hp i
  haveI : NeZero (p.val^e p) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have hz:((x i:ℕ):ZMod (p.val^e p))=PadicInt.toZModPow (e p) (d p i):=by
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (e p) (d p i))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx i p hp)
  have hm:(((ps.map (fun q=>q.val^e q)).prod:ℕ):ZMod (p.val^e p))=0:=
    (ZMod.natCast_eq_zero_iff _ _).mpr (selected_modulus_dvd ps e p hp)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,map_add,map_mul,map_natCast,hm,zero_mul,add_zero,hz]

#print axioms actual_six_ET_CRT
end D5ActualPadicCRT
