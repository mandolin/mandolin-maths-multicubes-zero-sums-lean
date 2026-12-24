import D5AtlasRawFiveCoprime
import D5AtlasRawSameTarget
namespace D5AtlasRawPreparedCoprime
open D5AtlasRawAxes D5AtlasRawFiveCoprime D5AtlasRawSameTarget D5AtlasRawFirstSelected D5AtlasRawSecondOutside D5AtlasRawSecondLocalStrong
/-- The two actual Prepared records themselves imply five raw
    moduli pairwise disjoint at every outside-S0 prime; no
    independent congruence witnesses supplied to this theorem. -/
theorem prepared_coprime (P0:Fin 5→ℤ)(d0:ℤ)(S0:Finset ℕ)(e01 es1 es2:ℕ→ℕ)(ars1 brs1 ars2 krs2:ℕ→ℤ)
    (fst:D5AtlasRawFirstPrepare.Prepared P0 d0 S0 e01 es1 ars1 brs1)
    (snd:D5AtlasRawSecondPrepare.Prepared (rawFirst P0 fst.a fst.b)
      (d0*rawD P0 fst.a fst.b) S0 fst.S1 (exactExp (d0*rawD P0 fst.a fst.b)) es2 ars2 krs2):
    pairwiseOutside S0 (five d0 P0 fst.a fst.b snd.a snd.k):=by
  apply actual_pairwise S0 d0 P0 fst.a fst.b snd.a snd.k fst.rawAt
  · intro p hp hs hD
    have H:p∣d0.natAbs:=(cast_dvd d0).mpr hD
    exact ⟨(fst.inside p hp hs (fst.dinc p hp H)).1,(fst.inside p hp hs (fst.dinc p hp H)).2.1⟩
  · intro p hp hs
    letI:Fact p.Prime:=⟨hp⟩
    let p0:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
    let q:=rawFirst p0 (fst.a:ZMod p) (fst.b:ZMod p)
    let Q:=rawFirst P0 fst.a fst.b
    have EQ:(fun i=>(Q i:ZMod p))=q:=raw_first_map (Int.castRingHom (ZMod p)) P0 fst.a fst.b
    change (d0:ZMod p)=0∨rawD p0 (fst.a:ZMod p) (fst.b:ZMod p)=0∨q 0+q 2=0→_
    intro H
    have hInc:p∈snd.S2:=by
      apply snd.earlyInc p hp
      rcases H with H|H|H
      · right
        apply (cast_dvd _).mpr
        rw [Int.cast_mul,H,zero_mul]
      · right
        apply (cast_dvd _).mpr
        have HD:((rawD P0 fst.a fst.b:ℤ):ZMod p)=0:=by simpa [p0,rawD,Int.cast_add,Int.cast_mul,Int.cast_pow] using H
        rw [Int.cast_mul,HD,mul_zero]
      · left
        apply (cast_dvd _).mpr
        rw [Int.cast_add,congrFun EQ 0,congrFun EQ 2]
        exact H
    have E:=snd.inside p hp hs hInc
    rw [EQ] at E
    exact E
  · intro p hp hs
    letI:Fact p.Prime:=⟨hp⟩
    have E:=snd.rawAt p hp hs
    have EQ:(fun i=>((rawFirst P0 fst.a fst.b i:ℤ):ZMod p))=rawFirst (fun i=>(P0 i:ZMod p)) (fst.a:ZMod p) (fst.b:ZMod p):=raw_first_map (Int.castRingHom (ZMod p)) P0 fst.a fst.b
    rw [EQ] at E
    exact E
#print axioms prepared_coprime
end D5AtlasRawPreparedCoprime

