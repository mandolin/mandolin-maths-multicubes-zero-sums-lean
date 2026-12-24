import D5AtlasRawFirstGlobal
import D5AtlasRawSecondGlobal
namespace D5AtlasRawFiveCoprime
open D5AtlasRawAxes D5AtlasRawFirstSelected D5AtlasRawSecondOutside D5AtlasRawSecondLocalStrong D5RayMove
def D2 {R:Type*}[CommRing R](Q:Fin 5→R)(a k:R):R:=a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2
def five (d0:ℤ)(P0:Fin 5→ℤ)(a b a2 k2:ℤ):Fin 5→ℤ:=
  let Q:=rawFirst P0 a b
  let W:=secondW Q a2 k2
  ![d0,rawD P0 a b,Q 0+Q 2,D2 Q a2 k2,V W]
def pairwiseOutside (S0:Finset ℕ)(n:Fin 5→ℤ):Prop:=
    ∀ p:ℕ,p.Prime→p∉S0→∀ i j:Fin 5,i≠j→¬(p∣(n i).natAbs∧p∣(n j).natAbs)
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ZMod p
theorem div_iff_zero (t:ℤ):p∣t.natAbs↔(t:K)=0:=by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h;exact Int.natAbs_dvd_natAbs.mp (by simpa using h)
  · intro h;exact_mod_cast Int.natAbs_dvd_natAbs.mpr h

/-- Exact residue expression of all five original integer moduli.
    Neither Q nor W is divided by any gcd. -/
theorem five_cast (d0:ℤ)(P0:Fin 5→ℤ)(a b a2 k2:ℤ):
    let P:Fin 5→K:=fun i=>(P0 i:K)
    let Q:=rawFirst P (a:K) (b:K)
    let W:=secondW Q (a2:K) (k2:K)
    (fun i=>(five d0 P0 a b a2 k2 i:K))=![(d0:K),rawD P (a:K) (b:K),Q 0+Q 2,D2 Q (a2:K) (k2:K),V W]:=by
  let P:Fin 5→K:=fun i=>(P0 i:K)
  let Q:=rawFirst P (a:K) (b:K)
  have EQ:(fun i=>((rawFirst P0 a b i:ℤ):K))=Q:=raw_first_map (Int.castRingHom K) P0 a b
  have EW:(fun i=>((secondW (rawFirst P0 a b) a2 k2 i:ℤ):K))=secondW Q (a2:K) (k2:K):=by
    have H:=D5RaySecondGlobalWitness.second_map (Int.castRingHom K) (rawFirst P0 a b) a2 k2
    change (fun i=>( (secondW (rawFirst P0 a b) a2 k2 i:ℤ):K))=secondW (fun i=>( (rawFirst P0 a b i:ℤ):K)) (a2:K) (k2:K) at H
    rw [EQ] at H
    exact H
  funext i
  fin_cases i
  · rfl
  · simp [five,rawD,P,map_add,map_mul,map_pow]
  · change ((rawFirst P0 a b 0+rawFirst P0 a b 2:ℤ):K)=Q 0+Q 2
    rw [Int.cast_add,congrFun EQ 0,congrFun EQ 2]
  · change ((D2 (rawFirst P0 a b) a2 k2:ℤ):K)=D2 Q (a2:K) (k2:K)
    simp only [D2,Int.cast_add,Int.cast_mul,Int.cast_pow,congrFun EQ 1,congrFun EQ 4,congrFun EQ 0,congrFun EQ 2]
  · change ((V (secondW (rawFirst P0 a b) a2 k2):ℤ):K)=_
    simp only [V,Int.cast_add,congrFun EW 1,congrFun EW 3]
    rfl

theorem five_pairs (d0 D1 B D2 V:K)
    (h0:d0=0→D1≠0∧B≠0)(h1:D1=0→B≠0)
    (hEarly:d0=0∨D1=0∨B=0→D2≠0∧V≠0)
    (h2:D2=0→V≠0):
    ∀ i j:Fin 5,i≠j→¬((![d0,D1,B,D2,V]:Fin 5→K) i=0∧(![d0,D1,B,D2,V]:Fin 5→K) j=0):=by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> tauto

theorem actual_pairwise (S0:Finset ℕ)(d0:ℤ)(P0:Fin 5→ℤ)(a b a2 k2:ℤ)
    (hFirst:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
      letI:Fact p.Prime:=⟨hp⟩
      RawAt (fun i=>(P0 i:ZMod p)) (a:ZMod p) (b:ZMod p))
    (hD0:∀ p:ℕ,∀ hp:p.Prime,p∉S0→(d0:ZMod p)=0→
      letI:Fact p.Prime:=⟨hp⟩
      let P:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
      let Q:=rawFirst P (a:ZMod p) (b:ZMod p)
      rawD P (a:ZMod p) (b:ZMod p)≠0∧Q 0+Q 2≠0)
    (hEarly:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
      letI:Fact p.Prime:=⟨hp⟩
      let P:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
      let Q:=rawFirst P (a:ZMod p) (b:ZMod p)
      (d0:ZMod p)=0∨rawD P (a:ZMod p) (b:ZMod p)=0∨Q 0+Q 2=0→
      BoxGood Q (a2:ZMod p) (k2:ZMod p))
    (hSecond:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
      letI:Fact p.Prime:=⟨hp⟩
      RawSecondAt (rawFirst (fun i=>(P0 i:ZMod p)) (a:ZMod p) (b:ZMod p)) (a2:ZMod p) (k2:ZMod p)):
    pairwiseOutside S0 (five d0 P0 a b a2 k2):=by
  intro p hp hs
  letI:Fact p.Prime:=⟨hp⟩
  intro i j hij
  rw [div_iff_zero,div_iff_zero]
  let P:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
  let Q:=rawFirst P (a:ZMod p) (b:ZMod p)
  let W:=secondW Q (a2:ZMod p) (k2:ZMod p)
  have E:=five_cast (p:=p) d0 P0 a b a2 k2
  change (fun i=>(five d0 P0 a b a2 k2 i:ZMod p))=![(d0:ZMod p),rawD P (a:ZMod p) (b:ZMod p),Q 0+Q 2,D2 Q (a2:ZMod p) (k2:ZMod p),V W] at E
  rw [congrFun E i,congrFun E j]
  apply five_pairs _ _ _ _ _ (hD0 p hp hs) (fun H=>((hFirst p hp hs).1 H).1) (fun H=>⟨(hEarly p hp hs H).1,(hEarly p hp hs H).2.1⟩)
    (fun H=>((hSecond p hp hs).1 H).2.1) i j hij
#print axioms actual_pairwise
end D5AtlasRawFiveCoprime

