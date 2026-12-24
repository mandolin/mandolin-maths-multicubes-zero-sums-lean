import D5AtlasRawSecondLocalStrong
import D5RayFinitePrimeSet
namespace D5AtlasRawSecondBoxesInt
open D5AtlasRawAxes D5AtlasRawSecondOutside D5AtlasRawSecondLocalStrong D5RayToOrdered
/-- All per-prime congruence boxes for the one fixed original Q.
    We choose divided k directly and define b2=B*k: prescribed
    S0 a,k boxes retained, early d0/D1 axis at full exponent,
    and every B-prime at an additional k≡0 mod p. -/
theorem second_boxes (Q:Fin 5→ℤ)(early:ℤ)(S0:Finset ℕ)(e0 es:ℕ→ℕ)(ars krs:ℕ→ℤ)
    (he0:∀ p:ℕ,p.Prime→p∣early.natAbs→1≤e0 p)
    (hS0:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0)
    (hAxis:∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∣early.natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2≠0∧q 1+q 3≠0∧(X (swap13 q)≠0∨Y (swap13 q)≠0∨Z (swap13 q)≠0))
    (hB:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2=0→q 1+q 3≠0∧RaySquare (-4/3:ZMod p) (q 4/(q 1+q 3)))
    (hA:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2≠0→q 1+q 3≠0∨q 0-q 2≠0):
    ∃ e:ℕ→ℕ,∃ ar kr:ℕ→ℤ,
      (∀ p∈S0,e p=es p∧ar p=ars p∧kr p=krs p)∧
      (∀ p:ℕ,p.Prime→p∉S0→p∣early.natAbs→e p=e0 p∧ar p=1∧kr p=0)∧
      (∀ p:ℕ,p.Prime→p∉S0→p∣(Q 0+Q 2).natAbs→e p=1∧ar p=1∧kr p=0)∧
      ∀ p:ℕ,∀ hp:p.Prime,p∉S0→∀ a k:ℤ,
      (((p^e p:ℕ):ℤ)∣a-ar p)→(((p^e p:ℕ):ℤ)∣k-kr p)→
      letI:Fact p.Prime:=⟨hp⟩
      BoxGood (fun i=>(Q i:ZMod p)) (a:ZMod p) (k:ZMod p):=by
  classical
  have HB (p:ℕ):∃ e:ℕ,∃ ar kr:ℤ,
    (p∈S0→e=es p∧ar=ars p∧kr=krs p)∧
    (p.Prime→p∉S0→p∣early.natAbs→e=e0 p∧ar=1∧kr=0)∧
    (p.Prime→p∉S0→p∣(Q 0+Q 2).natAbs→e=1∧ar=1∧kr=0)∧
    ∀ hp:p.Prime,p∉S0→∀ a k:ℤ,
      (((p^e:ℕ):ℤ)∣a-ar)→(((p^e:ℕ):ℤ)∣k-kr)→
      letI:Fact p.Prime:=⟨hp⟩
      BoxGood (fun i=>(Q i:ZMod p)) (a:ZMod p) (k:ZMod p):=by
    by_cases hS:p∈S0
    · refine ⟨es p,ars p,krs p,fun _=>⟨rfl,rfl,rfl⟩,?_,?_,?_⟩ <;> intro hp H <;> exact (H hS).elim
    by_cases hp:p.Prime
    · letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      have HBcast:p∣(Q 0+Q 2).natAbs→q 0+q 2=0:=by
        intro E
        have EI:(p:ℤ)∣Q 0+Q 2:=by exact Int.natAbs_dvd_natAbs.mp (by simpa using E)
        have C:((Q 0+Q 2:ℤ):ZMod p)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 EI
        simpa only [q,Int.cast_add] using C
      have HBnot:¬p∣(Q 0+Q 2).natAbs→q 0+q 2≠0:=by
        intro E C
        have HH:((Q 0+Q 2:ℤ):ZMod p)=0:=by simpa only [q,Int.cast_add] using C
        have H:(p:ℤ)∣Q 0+Q 2:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 HH
        exact E (by simpa using Int.natAbs_dvd_natAbs.mpr H)
      have Hcast (n:ℕ)(hn:1≤n)(a b:ℤ)(h:(((p^n:ℕ):ℤ)∣a-b)):
          (a:ZMod p)=(b:ZMod p):=by
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
        have H:p∣p^n:=dvd_pow_self _ (by omega)
        have HI:(p:ℤ)∣((p^n:ℕ):ℤ):=by exact_mod_cast H
        exact dvd_trans HI (dvd_neg.mp (by simpa only [neg_sub] using h))
      by_cases hE:p∣early.natAbs
      · obtain ⟨hB0,hA0,hXYZ⟩:=hAxis p hp hS hE
        refine ⟨e0 p,1,0,fun H=>(hS H).elim,fun _ _ _=>⟨rfl,rfl,rfl⟩,fun _ _ H=>(hB0 (HBcast H)).elim,?_⟩
        intro hp' _ a k ha hk
        have ha':(a:ZMod p)=1:=by simpa using Hcast (e0 p) (he0 p hp hE) a 1 ha
        have hk':(k:ZMod p)=0:=by simpa using Hcast (e0 p) (he0 p hp hE) k 0 hk
        rw [ha',hk']
        exact axis_early q hB0 hA0 hXYZ
      by_cases hBD:p∣(Q 0+Q 2).natAbs
      · obtain ⟨hA0,hSq⟩:=hB p hp hS (HBcast hBD)
        refine ⟨1,1,0,fun H=>(hS H).elim,fun _ _ H=>(hE H).elim,fun _ _ _=>⟨rfl,rfl,rfl⟩,?_⟩
        intro hp' _ a k ha hk
        have ha':(a:ZMod p)=1:=by simpa using Hcast 1 (by decide) a 1 ha
        have hk':(k:ZMod p)=0:=by simpa using Hcast 1 (by decide) k 0 hk
        rw [ha',hk']
        exact axis_B q (HBcast hBD) hA0 hSq
      · have hcard:6<Fintype.card (ZMod p):=by rw [ZMod.card];have H:=hS0 p hp hS;omega
        have h2:(2:ZMod p)≠0:=by
          intro E
          have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast E)
          have H':p≤2:=Nat.le_of_dvd (by decide) H
          have :=hS0 p hp hS
          omega
        have hC':q 0^3+q 1^3+q 2^3+q 3^3+q 4^3=0:=by
          have E:=congrArg (Int.castRingHom (ZMod p)) hC
          simp only [map_add,map_pow,map_zero] at E
          exact E
        obtain ⟨z,hz⟩:=general_box q hcard (HBnot hBD) h2 (hA p hp hS (HBnot hBD)) hC'
        refine ⟨1,z.val,1,fun H=>(hS H).elim,fun _ _ H=>(hE H).elim,fun _ _ H=>(hBD H).elim,?_⟩
        intro hp' _ a k ha hk
        have ha':(a:ZMod p)=z:=by simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using Hcast 1 (by decide) a (z.val:ℤ) ha
        have hk':(k:ZMod p)=1:=by simpa using Hcast 1 (by decide) k 1 hk
        rw [ha',hk']
        exact hz
    · refine ⟨0,0,0,fun h=>(hS h).elim,fun h=>(hp h).elim,fun h=>(hp h).elim,fun h=>(hp h).elim⟩
  choose e ar kr H using HB
  exact ⟨e,ar,kr,fun p h=>(H p).1 h,fun p hp hs hd=>(H p).2.1 hp hs hd,fun p hp hs hd=>(H p).2.2.1 hp hs hd,fun p=>(H p).2.2.2⟩
#print axioms second_boxes
end D5AtlasRawSecondBoxesInt

