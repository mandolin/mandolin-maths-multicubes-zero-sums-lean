import D5AtlasRawGlobalLine
import Mathlib.Data.Nat.Factors
namespace D5AtlasRawLineAuto
open Polynomial D5AtlasRawGlobalLine D5ActualCommonScale
variable {n:ℕ}
/-- Finite exceptional prime list is built from the actual Bezout
    constant and actual prescribed primes, never guessed. The two
    endpoint witnesses ensure a good residue at every new bad prime;
    all old p^e boxes remain at t=0. -/
theorem line_auto (S:Finset ℕ)(hS:∀ p∈S,p.Prime)(e0:ℕ→ℕ)
    (he0:∀ p∈S,1≤e0 p)(f g:Fin n→ℤ[X])(R:ℤ)(F:ℤ[X])(hF:F≠0)(hR:R≠0)
    (hbez:∑ i,g i*f i=C R)
    (hEnds:∀ p:ℕ,∀ hp:p.Prime,p∉S→p∣R.natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      (∃ i,eval₂ (Int.castRingHom (ZMod p)) 0 (f i)≠0)∨
        (∃ i,eval₂ (Int.castRingHom (ZMod p)) 1 (f i)≠0)):
    ∃ t:ℕ,(∀ p∈S,t≡0 [MOD p^e0 p])∧F.eval (t:ℤ)≠0∧
      ∀ q:ℕ,∀ hq:q.Prime,q∉S→
        letI:Fact q.Prime:=⟨hq⟩
        ∃ i,eval₂ (Int.castRingHom (ZMod q)) (t:ZMod q) (f i)≠0:=by
  classical
  let T:Finset ℕ:=S∪R.natAbs.primeFactors
  let ps:List PrimePlace:=(T.subtype Nat.Prime).toList
  have hps:ps.Nodup:=Finset.nodup_toList _
  have hmem (p:PrimePlace):p∈ps↔p.val∈T:=by
    simp [ps]
  let e (p:PrimePlace):ℕ:=if p.val∈S then e0 p.val else 1
  let r (p:PrimePlace):ℕ:=if p.val∈S then 0 else
    if ∃ i,eval₂ (Int.castRingHom (ZMod p.val)) 0 (f i)≠0 then 0 else 1
  have hInc(p:PrimePlace)(hs:p.val∉S)(H:p.val∣R.natAbs):p∈ps:=by
    apply (hmem p).mpr
    exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨p.property,H,Int.natAbs_ne_zero.mpr hR⟩)
  have he (p:PrimePlace)(hp:p∈ps):1≤e p:=by
    unfold e
    split_ifs with h
    · exact he0 p.val h
    · omega
  have HG (p:PrimePlace)(hp:p∈ps)(hs:p.val∉S):
      letI:Fact p.val.Prime:=⟨p.property⟩
      ∃ i,eval₂ (Int.castRingHom (ZMod p.val)) (r p:ZMod p.val) (f i)≠0:=by
    letI:Fact p.val.Prime:=⟨p.property⟩
    have HM:(p.val)∈R.natAbs.primeFactors:=(Finset.mem_union.mp ((hmem p).mp hp)).resolve_left hs
    have HD:= (Nat.mem_primeFactors.mp HM).2.1
    rcases hEnds p.val p.property hs HD with H|H
    · simpa only [r,hs,if_false,if_pos H,Nat.cast_zero] using H
    · by_cases h:∃ i,eval₂ (Int.castRingHom (ZMod p.val)) 0 (f i)≠0
      · simpa only [r,hs,if_false,if_pos h,Nat.cast_zero] using h
      · simpa only [r,hs,if_false,if_neg h,Nat.cast_one] using H
  obtain ⟨t,ht,hFt,hAll⟩:=global_line ps hps e r S f g R F hF hR hbez hInc he HG
  refine ⟨t,?_,hFt,hAll⟩
  intro p hp
  let pp:PrimePlace:=⟨p,hS p hp⟩
  have H:pp∈ps:=(hmem pp).mpr (Finset.mem_union_left _ hp)
  simpa [e,r,pp,hp] using ht pp H
#print axioms line_auto
end D5AtlasRawLineAuto


