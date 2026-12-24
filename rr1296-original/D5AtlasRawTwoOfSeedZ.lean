import D5AtlasRawFirstOfSeed
import D5AtlasRawPreparedCoprime
import D5AtlasRawSameTargetZ
namespace D5AtlasRawTwoOfSeedZ
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawFirstD0 D5AtlasRawSameTarget D5RaySelectionInterface
theorem two_of_seedZ (law:FiveRaySelectionLaw)(P:Fin 5→ℤ)(c r w:ℤ)(S0:Finset ℕ)
    (es1 es2:ℕ→ℕ)(ars1 brs1 ars2 krs2:ℕ→ℤ)
    (hC:cube P=0)(hD0:d0 P c r w≠0)
    (hS0:∀ p∈S0,p.Prime)(hLarge:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hGuard:let P0:=sec P c r w
      P0 0+P0 1≠0∧P0 2+P0 3≠0∧P0 0+P0 1+P0 2+P0 3≠0∧P0 1+P0 2≠0∧
      (P0 0+P0 1)*(P0 0-P0 1)^2+(P0 2+P0 3)*(P0 2-P0 3)^2≠0)
    (hSeed:∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∣(d0 P c r w).natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      ((polar P (Araw c r w):ℤ):ZMod p)≠0∧(c:ZMod p)≠0∧(r:ZMod p)≠0∧
      Araw (c:ZMod p) (r:ZMod p) (w:ZMod p) 0+Araw (c:ZMod p) (r:ZMod p) (w:ZMod p) 1≠0)
    (hZ0:sec P c r w 4≠0)
    (hInitial:∀ p:ℕ,∀ hp:p.Prime,p∉S0→¬p∣(d0 P c r w).natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      let P0:=sec P c r w
      let x:ZMod p:=P0 0
      let y:ZMod p:=P0 1
      let w0:ZMod p:=P0 2
      let l:ZMod p:=P0 3
      (x+y≠0∨w0+l≠0)∧
      ((x+y)*(y+w0)≠0∨(x+y)*(x-y)+(w0+l)*(w0-l)≠0∨(w0+l)*(x+l)≠0)∧
      ((x+y)*(x-y)≠0∨(w0+l)*(w0-l)≠0)):
    ∃ fst:D5AtlasRawFirstPrepare.Prepared (sec P c r w) (d0 P c r w) S0
      (exactExp (d0 P c r w)) es1 ars1 brs1,
      ∃ snd:D5AtlasRawSecondPrepare.Prepared (rawFirst (sec P c r w) fst.a fst.b)
        (d0 P c r w*rawD (sec P c r w) fst.a fst.b) S0 fst.S1
        (exactExp (d0 P c r w*rawD (sec P c r w) fst.a fst.b)) es2 ars2 krs2,
        D5AtlasRawFiveCoprime.pairwiseOutside S0
          (D5AtlasRawFiveCoprime.five (d0 P c r w) (sec P c r w) fst.a fst.b snd.a snd.k)∧Z (D5RayMove.secondW (rawFirst (sec P c r w) fst.a fst.b) snd.a snd.k)≠0:=by
  obtain ⟨fst⟩:=D5AtlasRawFirstOfSeed.first_of_seed law P c r w S0 es1 ars1 brs1
    hC hD0 hS0 hLarge hGuard hSeed hInitial
  obtain ⟨snd,hZ⟩:=D5AtlasRawSameTargetZ.second_of_firstZ law P c r w S0 es1 ars1 brs1 fst hD0 hS0 hLarge hSeed hZ0 es2 ars2 krs2
  exact ⟨fst,snd,D5AtlasRawPreparedCoprime.prepared_coprime (sec P c r w) (d0 P c r w) S0
    (exactExp (d0 P c r w)) es1 es2 ars1 brs1 ars2 krs2 fst snd,hZ⟩
#print axioms two_of_seedZ
end D5AtlasRawTwoOfSeedZ
