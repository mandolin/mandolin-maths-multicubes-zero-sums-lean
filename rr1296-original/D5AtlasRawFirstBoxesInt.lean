import D5AtlasRawFirstLocal
import D5AtlasRawFirstD0
import D5RayFinitePrimeSet
namespace D5AtlasRawFirstBoxesInt
open D5AtlasRawAxes D5AtlasRawFirstLocal
/-- On the fixed RAW P0, prepare one integer congruence box per
    prime in advance. d0 precision is supplied explicitly; S0
    local choices are retained as given, not normalized. -/
theorem first_boxes (P0:Fin 5→ℤ)(d0:ℤ)(S0:Finset ℕ)(e0:ℕ→ℕ)
    (es:ℕ→ℕ)(ars brs:ℕ→ℤ)
    (he0:∀ p:ℕ,p.Prime→p∣d0.natAbs→1≤e0 p)
    (hS0:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hAxis:∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∣d0.natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      let P:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
      rawD P 1 0≠0∧rawFirst P 1 0 0+rawFirst P 1 0 2≠0∧rawFirst P 1 0 1+rawFirst P 1 0 3≠0)
    (hInitial:∀ p:ℕ,∀ hp:p.Prime,p∉S0→¬p∣d0.natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      let x:ZMod p:=P0 0
      let y:ZMod p:=P0 1
      let w:ZMod p:=P0 2
      let l:ZMod p:=P0 3
      (x+y≠0∨w+l≠0)∧
      ((x+y)*(y+w)≠0∨(x+y)*(x-y)+(w+l)*(w-l)≠0∨(w+l)*(x+l)≠0)∧
      ((x+y)*(x-y)≠0∨(w+l)*(w-l)≠0)):
    ∃ e:ℕ→ℕ,∃ ar br:ℕ→ℤ, (∀ p∈S0,e p=es p∧ar p=ars p∧br p=brs p)∧
      (∀ p:ℕ,p.Prime→p∉S0→p∣d0.natAbs→e p=e0 p∧ar p=1∧br p=0)∧
      ∀ p:ℕ,∀ hp:p.Prime,p∉S0→∀ a b:ℤ,
        (((p^e p:ℕ):ℤ)∣a-ar p)→(((p^e p:ℕ):ℤ)∣b-br p)→
        letI:Fact p.Prime:=⟨hp⟩
        let P:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
        let Q:=rawFirst P (a:ZMod p) (b:ZMod p)
        rawD P (a:ZMod p) (b:ZMod p)≠0∧Q 0+Q 2≠0∧(Q 1+Q 3≠0∨Q 0-Q 2≠0):=by
  classical
  have Hb (p:ℕ):∃ e:ℕ,∃ ar br:ℤ, (p∈S0→e=es p∧ar=ars p∧br=brs p)∧
    (p.Prime→p∉S0→p∣d0.natAbs→e=e0 p∧ar=1∧br=0)∧
    ∀ hp:p.Prime,p∉S0→∀ a b:ℤ,
      (((p^e:ℕ):ℤ)∣a-ar)→(((p^e:ℕ):ℤ)∣b-br)→
      letI:Fact p.Prime:=⟨hp⟩
      let P:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
      let Q:=rawFirst P (a:ZMod p) (b:ZMod p)
      rawD P (a:ZMod p) (b:ZMod p)≠0∧Q 0+Q 2≠0∧(Q 1+Q 3≠0∨Q 0-Q 2≠0):=by
    by_cases hS:p∈S0
    · refine ⟨es p,ars p,brs p,fun _=>⟨rfl,rfl,rfl⟩,?_,?_⟩ <;> intro hp H <;> exact (H hS).elim
    by_cases hp:p.Prime
    · letI:Fact p.Prime:=⟨hp⟩
      let P:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
      have Hcast (n:ℕ)(hn:1≤n)(a b:ℤ)(h:(((p^n:ℕ):ℤ)∣a-b)):
          (a:ZMod p)=(b:ZMod p):=by
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
        have H:p∣p^n:=dvd_pow_self _ (by omega)
        have HI:(p:ℤ)∣((p^n:ℕ):ℤ):=by exact_mod_cast H
        exact dvd_trans HI (dvd_neg.mp (by simpa only [neg_sub] using h))
      by_cases hd:p∣d0.natAbs
      · refine ⟨e0 p,1,0,fun h=>(hS h).elim,fun _ _ _=>⟨rfl,rfl,rfl⟩,?_⟩
        intro hp' _ a b ha hb
        have ha':(a:ZMod p)=1:=by simpa using Hcast (e0 p) (he0 p hp hd) a 1 ha
        have hb':(b:ZMod p)=0:=by simpa using Hcast (e0 p) (he0 p hp hd) b 0 hb
        rw [ha',hb']
        obtain ⟨hD,hB,hA⟩:=hAxis p hp hS hd
        exact ⟨hD,hB,Or.inl hA⟩
      · have hcard:6<Fintype.card (ZMod p):=by rw [ZMod.card];have H:=hS0 p hp hS;omega
        have h2:(2:ZMod p)≠0:=by
          intro E
          have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast E)
          have H':p≤2:=Nat.le_of_dvd (by decide) H
          have :=hS0 p hp hS
          omega
        obtain ⟨hu,hB,hA⟩:=hInitial p hp hS hd
        obtain ⟨z,hz⟩:=first_box (P 0) (P 1) (P 2) (P 3) (P 4) hcard h2 hu hB hA
        refine ⟨1,z.val,1,fun h=>(hS h).elim,fun _ _ h=>(hd h).elim,?_⟩
        intro hp' _ a b ha hb
        have ha':(a:ZMod p)=z:=by
          have E:=Hcast 1 (by decide) a (z.val:ℤ) ha
          simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using E
        have hb':(b:ZMod p)=1:=by simpa using Hcast 1 (by decide) b 1 hb
        rw [ha',hb']
        have HP:![P 0,P 1,P 2,P 3,P 4]=P:=by funext i;fin_cases i <;> rfl
        simpa only [HP] using hz
    · refine ⟨0,0,0,fun h=>(hS h).elim,fun h=>(hp h).elim,fun h=>(hp h).elim⟩
  choose e ar br H using Hb
  exact ⟨e,ar,br,fun p h=>(H p).1 h,fun p hp hs hd=>(H p).2.1 hp hs hd,fun p=>(H p).2.2⟩
#print axioms first_boxes
end D5AtlasRawFirstBoxesInt

