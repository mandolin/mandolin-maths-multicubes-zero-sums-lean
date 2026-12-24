import D5AtlasRawSecondPrepare
import Mathlib.Data.Nat.Factorization.Basic
namespace D5AtlasRawSameTarget
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawEarlyReady D5RaySelectionInterface
abbrev sec (P:Fin 5→ℤ)(c r w:ℤ):Fin 5→ℤ:=secant (Araw c r w) P
abbrev d0 (P:Fin 5→ℤ)(c r w:ℤ):ℤ:=polar (Araw c r w) P
def exactExp (t:ℤ)(p:ℕ):ℕ:=t.natAbs.factorization p

theorem exactExp_pos (t:ℤ)(hn:t≠0)(p:ℕ)(hp:p.Prime)(h:p∣t.natAbs):1≤exactExp t p:=
  (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hn)).mp h

theorem cast_dvd {p:ℕ}(t:ℤ):p∣t.natAbs↔(t:ZMod p)=0:=by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h;exact Int.natAbs_dvd_natAbs.mp (by simpa using h)
  · intro h;exact_mod_cast Int.natAbs_dvd_natAbs.mpr h

theorem cast_congruence (p:ℕ)(n:ℕ)(hn:1≤n)(a b:ℤ)(h:(((p^n:ℕ):ℤ)∣a-b)):
    (a:ZMod p)=(b:ZMod p):=by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
  have H:p∣p^n:=dvd_pow_self _ (by omega)
  have HI:(p:ℤ)∣((p^n:ℕ):ℤ):=by exact_mod_cast H
  exact dvd_trans HI (dvd_neg.mp (by simpa only [neg_sub] using h))

/-- Compose the second raw selector on the very same actual first
    output, with the full d0/D1 early-axis guards derived from the
    original seed and selected centers. No second independent Q. -/
theorem second_of_first (law:FiveRaySelectionLaw)(P:Fin 5→ℤ)(c r w:ℤ)
    (S0:Finset ℕ)(es1:ℕ→ℕ)(ars1 brs1:ℕ→ℤ)
    (fst:D5AtlasRawFirstPrepare.Prepared (sec P c r w) (d0 P c r w) S0 (exactExp (d0 P c r w)) es1 ars1 brs1)
    (hD0:d0 P c r w≠0)(hS0:∀ p∈S0,p.Prime)(hLarge:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hSeed:∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∣(d0 P c r w).natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      ((polar P (Araw c r w):ℤ):ZMod p)≠0∧(c:ZMod p)≠0∧(r:ZMod p)≠0∧
      Araw (c:ZMod p) (r:ZMod p) (w:ZMod p) 0+Araw (c:ZMod p) (r:ZMod p) (w:ZMod p) 1≠0)
    (es2:ℕ→ℕ)(ars2 krs2:ℕ→ℤ):
    Nonempty (D5AtlasRawSecondPrepare.Prepared (rawFirst (sec P c r w) fst.a fst.b)
      ((d0 P c r w)*rawD (sec P c r w) fst.a fst.b) S0 fst.S1
      (exactExp ((d0 P c r w)*rawD (sec P c r w) fst.a fst.b)) es2 ars2 krs2):=by
  let P0:=sec P c r w
  let Q:=rawFirst P0 fst.a fst.b
  let early:=d0 P c r w*rawD P0 fst.a fst.b
  have hE:early≠0:=mul_ne_zero hD0 fst.D1nz
  have hAxis (p:ℕ)(hp:p.Prime)(h0:p∉S0)(he:p∣early.natAbs):
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2≠0∧q 1+q 3≠0∧(X (swap13 q)≠0∨Y (swap13 q)≠0∨Z (swap13 q)≠0):=by
    letI:Fact p.Prime:=⟨hp⟩
    let f:ℤ→+*ZMod p:=Int.castRingHom _
    let p0:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
    let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
    have HE:(early:ZMod p)=0:=(cast_dvd early).mp he
    change ((d0 P c r w*rawD P0 fst.a fst.b:ℤ):ZMod p)=0 at HE
    rw [Int.cast_mul] at HE
    rcases mul_eq_zero.mp HE with HD0|HD1
    · have Hd:p∣(d0 P c r w).natAbs:=(cast_dvd _).mpr HD0
      obtain ⟨hq,hc,hr,hA⟩:=hSeed p hp h0 Hd
      obtain ⟨ha,hb⟩:=fst.early p hp h0 Hd
      have epos:=exactExp_pos (d0 P c r w) hD0 p hp Hd
      have HA:(fst.a:ZMod p)=1:=by simpa using cast_congruence p _ epos fst.a 1 ha
      have HB:(fst.b:ZMod p)=0:=by simpa using cast_congruence p _ epos fst.b 0 (by simpa using hb)
      have h12:(12:ZMod p)≠0:=by
        intro E
        have H:p∣12:=(ZMod.natCast_eq_zero_iff 12 p).1 (by exact_mod_cast E)
        have HH:=Nat.le_of_dvd (by decide:0<12) H
        have :=hLarge p hp h0
        omega
      exact seed_early f P c r w fst.a fst.b HD0 hq hc hr hA h12 HA HB
    · have HD:rawD p0 (fst.a:ZMod p) (fst.b:ZMod p)=0:=by simpa [rawD,p0,Int.cast_add,Int.cast_mul,Int.cast_pow] using HD1
      obtain ⟨_,_,hab,hdiff,hJ⟩:=fst.Daxis p hp h0 HD
      have h2:(2:ZMod p)≠0:=by
        intro E
        have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast E)
        have HH:=Nat.le_of_dvd (by decide:0<2) H
        have :=hLarge p hp h0
        omega
      have hd:(fst.b:ZMod p)-(fst.a:ZMod p)≠0:=fun E=>hdiff (by linear_combination -E)
      have EQ:q=rawFirst p0 (fst.a:ZMod p) (fst.b:ZMod p):=raw_first_map f P0 fst.a fst.b
      change q 0+q 2≠0∧q 1+q 3≠0∧(X (swap13 q)≠0∨Y (swap13 q)≠0∨Z (swap13 q)≠0)
      rw [EQ]
      exact D1_early p0 _ _ HD hJ hab hd h2
  have hB (p:ℕ)(hp:p.Prime)(h0:p∉S0):
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2=0→q 1+q 3≠0∧D5RayToOrdered.RaySquare (-4/3:ZMod p) (q 4/(q 1+q 3)):=by
    letI:Fact p.Prime:=⟨hp⟩
    let f:ℤ→+*ZMod p:=Int.castRingHom _
    let p0:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
    let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
    have EQ:q=rawFirst p0 (fst.a:ZMod p) (fst.b:ZMod p):=raw_first_map f P0 fst.a fst.b
    change q 0+q 2=0→q 1+q 3≠0∧D5RayToOrdered.RaySquare (-4/3:ZMod p) (q 4/(q 1+q 3))
    rw [EQ]
    intro E
    exact ((fst.rawAt p hp h0).2.1 E).2
  have hA (p:ℕ)(hp:p.Prime)(h0:p∉S0):
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2≠0→q 1+q 3≠0∨q 0-q 2≠0:=by
    letI:Fact p.Prime:=⟨hp⟩
    let f:ℤ→+*ZMod p:=Int.castRingHom _
    let p0:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
    let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
    have EQ:q=rawFirst p0 (fst.a:ZMod p) (fst.b:ZMod p):=raw_first_map f P0 fst.a fst.b
    change q 0+q 2≠0→q 1+q 3≠0∨q 0-q 2≠0
    rw [EQ]
    exact (fst.rawAt p hp h0).2.2
  exact D5AtlasRawSecondPrepare.prepare law Q early S0 fst.S1 (exactExp early) es2 ars2 krs2 hS0 hLarge
    fst.cubic hE fst.guard (exactExp_pos early hE) hAxis hB hA
#print axioms second_of_first
end D5AtlasRawSameTarget

