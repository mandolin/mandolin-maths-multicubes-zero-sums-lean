import D5AtlasRawLineCRT
import Mathlib.Algebra.Polynomial.Roots
namespace D5AtlasRawGlobalLine
open Polynomial D5AtlasRawLineCRT D5ActualPadicCRT D5ActualCommonScale
variable {n:ℕ}
/-- One integral affine-line parameter has every prescribed p^e
    residue and avoids every finite characteristic-zero root, without
    replacing the chosen line or its local residues. -/
theorem crt_avoid (ps:List PrimePlace)(hn:ps.Nodup)(e r:PrimePlace→ℕ)(F:ℤ[X])(hF:F≠0):
    ∃ t:ℕ,(∀ p∈ps,t≡r p [MOD p.val^e p])∧F.eval (t:ℤ)≠0:=by
  obtain ⟨t,ht⟩:=crt_places ps hn e r
  let M:ℕ:=(ps.map (fun p=>p.val^e p)).prod
  have hM:M≠0:=by
    apply List.prod_ne_zero
    intro E
    obtain ⟨p,_,hp⟩:=List.mem_map.mp E
    exact pow_ne_zero _ p.property.ne_zero hp
  let a:ℕ→ℤ:=fun j=>(t:ℤ)+(M:ℤ)*(j:ℤ)
  have ha:Function.Injective a:=by
    intro x y H
    change (t:ℤ)+(M:ℤ)*(x:ℤ)=(t:ℤ)+(M:ℤ)*(y:ℤ) at H
    have HE:(M:ℤ)*((x:ℤ)-(y:ℤ))=0:=by linear_combination H
    have HM:(M:ℤ)≠0:=by exact_mod_cast hM
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp HE).resolve_left HM)
  have H:∃ j:ℕ,F.eval (a j)≠0:=by
    by_contra! E
    have Hs:Set.range a⊆{x:ℤ|IsRoot F x}:=by
      rintro x ⟨j,rfl⟩
      exact E j
    exact (Set.infinite_range_of_injective ha) ((finite_setOfPred_isRoot hF).subset Hs)
  obtain ⟨j,hj⟩:=H
  refine ⟨t+M*j,?_,?_⟩
  · intro p hp
    have HM:p.val^e p∣M:=selected_modulus_dvd ps e p hp
    have HJ:(M*j)≡0 [MOD p.val^e p]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left HM j)
    simpa only [add_zero] using (ht p hp).add HJ
  · simpa only [Nat.cast_add,Nat.cast_mul] using hj

/-- Simultaneous good residues on all outside-S primes. At finitely
    many primes dividing the actual integral Bezout constant, the
    chosen local line residues must be GOOD (not independent roots).
    Away from the constant, the exact polynomial Bezout identity wins. -/
theorem global_line (ps:List PrimePlace)(hn:ps.Nodup)(e r:PrimePlace→ℕ)
    (S:Finset ℕ)(f g:Fin n→ℤ[X])(R:ℤ)(F:ℤ[X])(hF:F≠0)(hR:R≠0)
    (hbez:∑ i,g i*f i=C R)
    (hInc:∀ p:PrimePlace,p.val∉S→p.val∣R.natAbs→p∈ps)
    (he:∀ p∈ps,1≤e p)
    (hGood:∀ p:PrimePlace,p∈ps→p.val∉S→
      letI:Fact p.val.Prime:=⟨p.property⟩
      ∃ i,eval₂ (Int.castRingHom (ZMod p.val)) (r p:ZMod p.val) (f i)≠0):
    ∃ t:ℕ,(∀ p∈ps,t≡r p [MOD p.val^e p])∧F.eval (t:ℤ)≠0∧
      ∀ q:ℕ,∀ hq:q.Prime,q∉S→
        letI:Fact q.Prime:=⟨hq⟩
        ∃ i,eval₂ (Int.castRingHom (ZMod q)) (t:ZMod q) (f i)≠0:=by
  obtain ⟨t,ht,hFt⟩:=crt_avoid ps hn e r F hF
  refine ⟨t,ht,hFt,?_⟩
  intro q hq hs
  letI:Fact q.Prime:=⟨hq⟩
  let p:PrimePlace:=⟨q,hq⟩
  by_cases H:q∣R.natAbs
  · have hp:p∈ps:=hInc p hs H
    have HE:q∣q^e p:=dvd_pow_self _ (by have :=he p hp;omega)
    have Hcast:(t:ZMod q)=(r p:ZMod q):=(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((ht p hp).of_dvd HE)
    rw [Hcast]
    exact hGood p hp hs
  · have HR:(R:ZMod q)≠0:=by
      intro E
      apply H
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp E)
    have E:=no_common_root q f g R hbez HR (t:ℤ)
    simpa only [Int.cast_natCast] using E
#print axioms crt_avoid
#print axioms global_line
end D5AtlasRawGlobalLine




