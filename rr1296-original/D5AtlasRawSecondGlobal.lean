import D5AtlasRawSecondBoxesInt
import D5AtlasRawSecondSelected
import D5RaySecondGlobalSelect
namespace D5AtlasRawSecondGlobal
open D5RaySelectionInterface D5RayNormLattice D5RaySecondSelectedOutside D5RaySecondDiscriminant D5RayFinitePrimeSet
open D5AtlasRawAxes D5AtlasRawSecondOriginalForm D5AtlasRawSecondOutside D5AtlasRawSecondLocalStrong D5AtlasRawSecondSelected

/-- Same actual RAW Q, one second choice (a,k), exactly b2=B*k.
    Both deep ray hypotheses and all finite boxes are explicit.
    No gcd normalization of either Q or W. -/
theorem select (law:FiveRaySelectionLaw)(Q:Fin 5→ℤ)(early:ℤ)(S0 S1:Finset ℕ)
    (hS0:∀ p∈S0,p.Prime)(hLarge:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0)
    (hB:sd2 Q≠0)(hA:A2 Q≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)
    (hExtra:Q 1+Q 4-Q 3≠0)(hEarly:early≠0)
    (es:ℕ→ℕ)(ars krs:ℕ→ℤ)(e0 e:ℕ→ℕ)(ar kr:ℕ→ℤ)
    (hsmall:∀ p∈S0,e p=es p∧ar p=ars p∧kr p=krs p)
    (hEarlyBox:∀ p:ℕ,p.Prime→p∉S0→p∣early.natAbs→e p=e0 p∧ar p=1∧kr p=0)
    (hBBox:∀ p:ℕ,p.Prime→p∉S0→p∣(Q 0+Q 2).natAbs→e p=1∧ar p=1∧kr p=0)
    (hbox:∀ p:ℕ,∀ hp:p.Prime,p∉S0→∀ a k:ℤ,
      (((p^e p:ℕ):ℤ)∣a-ar p)→(((p^e p:ℕ):ℤ)∣k-kr p)→
      letI:Fact p.Prime:=⟨hp⟩
      BoxGood (fun i=>(Q i:ZMod p)) (a:ZMod p) (k:ZMod p))(bad:Finset ℚ):
    ∃ a k:ℤ,a≠0∧G (A2 Q) (B2 Q) (C2 Q) a k≠0∧((k:ℚ)/a)∉bad∧
      (∀ p∈S0,(((p^es p:ℕ):ℤ)∣a-ars p)∧(((p^es p:ℕ):ℤ)∣k-krs p)∧
        (((p^es p:ℕ):ℤ)∣sd2 Q*k-sd2 Q*krs p))∧
      (∀ p:ℕ,p.Prime→p∉S0→p∣early.natAbs→(((p^e0 p:ℕ):ℤ)∣a-1)∧(((p^e0 p:ℕ):ℤ)∣k)∧(((p^e0 p:ℕ):ℤ)∣sd2 Q*k))∧
      (∀ p:ℕ,p.Prime→p∉S0→p∣(Q 0+Q 2).natAbs→(p:ℤ)∣a-1∧(sd2 Q*(p:ℤ))∣sd2 Q*k)∧
      ∃ S:Finset ℕ,S0⊆S∧(∀ p∈S1,p.Prime→p∈S)∧
      (∀ p:ℕ,p.Prime→p∣(Q 0+Q 2).natAbs∨p∣early.natAbs→p∈S)∧
      (∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∈S→
        letI:Fact p.Prime:=⟨hp⟩
        BoxGood (fun i=>(Q i:ZMod p)) (a:ZMod p) (k:ZMod p))∧
      (∀ p:ℕ,∀ hp:p.Prime,p∉S0→
        letI:Fact p.Prime:=⟨hp⟩
        RawSecondAt (fun i=>(Q i:ZMod p)) (a:ZMod p) (k:ZMod p)):=by
  let A:=A2 Q
  let B:=B2 Q
  let C:=C2 Q
  let D:=B^2-4*A*C
  let s:=sd2 Q
  let t:=sn2 Q
  let k0:ℤ:=(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2
  let N:ℚ:=(-4/3:ℚ)^3*(((t:ℚ)/s)^3+1/4)
  obtain ⟨hd,hN⟩:=second_square_class Q hC hB
  have h0:(-4/3:ℚ)/(s:ℚ)^2≠0:=div_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hB))
  have hN0:N≠0:=by change N=(D:ℚ)*((-4/3:ℚ)/(s:ℚ)^2)^2 at hN;rw [hN];exact mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ h0)
  have hnum:N.num≠0:=by intro E;apply hN0;exact Rat.num_eq_zero.mp E
  have hden:(N.den:ℤ)≠0:=by exact_mod_cast N.den_nz
  let L:List ℤ:=[6*A*D*s,N.num,N.den,Q 1+Q 4,k0,s,Q 1+Q 4-Q 3,early,A]
  let S:=S0∪(S1.filter Nat.Prime)∪finiteBad L
  have hSprime:∀ p∈S,p.Prime:=by
    intro p hp
    rcases Finset.mem_union.mp hp with H|H
    · rcases Finset.mem_union.mp H with H|H
      · exact hS0 p H
      · exact (Finset.mem_filter.mp H).2
    · exact all_prime L p H
  have hInc (t:ℤ)(h:t∈L)(hn:t≠0)(p:ℕ)(hp:p.Prime)(H:p∣t.natAbs):p∈S:=
    Finset.mem_union_right _ (includes_divisor L t h hn p hp H)
  have HS0:S0⊆S:=fun p hp=>Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have HS1:∀ p∈S1,p.Prime→p∈S:=fun p hp H=>Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,H⟩))
  have Hinc:∀ p:ℕ,p.Prime→p∣(Q 0+Q 2).natAbs∨p∣early.natAbs→p∈S:=by
    intro p hp H
    rcases H with H|H
    · exact hInc s (by simp [L]) hB p hp H
    · exact hInc early (by simp [L]) hEarly p hp H
  obtain ⟨a,k,ha,hG,hbad,hra,hrk,hnew⟩:=law A B C t s S e ar kr bad hA hd hB ⟨(-4/3:ℚ)/(s:ℚ)^2,h0,hN⟩
    hSprime
    (fun p hp h=>hInc (6*A*D*s) (by simp [L]) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) hd) hB) p hp h)
    (by intro p hp;change (p∣N.num.natAbs∨p∣N.den)→p∈S;intro H
        rcases H with H|H
        · exact hInc N.num (by simp [L]) hnum p hp H
        · exact hInc (N.den:ℤ) (by simp [L]) hden p hp (by simpa using H))
  have hSmall (p:ℕ)(hp:p∈S0):(((p^es p:ℕ):ℤ)∣a-ars p)∧(((p^es p:ℕ):ℤ)∣k-krs p)∧
      (((p^es p:ℕ):ℤ)∣sd2 Q*k-sd2 Q*krs p):=by
    obtain ⟨E0,E1,E2⟩:=hsmall p hp
    have H:=HS0 hp
    have HA:(((p^es p:ℕ):ℤ)∣a-ars p):=by simpa [E0,E1] using hra p H
    have HK:(((p^es p:ℕ):ℤ)∣k-krs p):=by simpa [E0,E2] using hrk p H
    have HB:(((p^es p:ℕ):ℤ)∣sd2 Q*(k-krs p)):=full_axis_precision _ _ _ HK
    exact ⟨HA,HK,by simpa [mul_sub] using HB⟩
  have hEarly' (p:ℕ)(hp:p.Prime)(hs:p∉S0)(h:p∣early.natAbs):
      (((p^e0 p:ℕ):ℤ)∣a-1)∧(((p^e0 p:ℕ):ℤ)∣k)∧(((p^e0 p:ℕ):ℤ)∣sd2 Q*k):=by
    obtain ⟨E0,E1,E2⟩:=hEarlyBox p hp hs h
    have H:=Hinc p hp (Or.inr h)
    have HA:(((p^e0 p:ℕ):ℤ)∣a-1):=by simpa [E0,E1] using hra p H
    have HK:(((p^e0 p:ℕ):ℤ)∣k):=by simpa [E0,E2] using hrk p H
    exact ⟨HA,HK,full_axis_precision _ _ _ HK⟩
  have hB' (p:ℕ)(hp:p.Prime)(hs:p∉S0)(h:p∣(Q 0+Q 2).natAbs):
      (p:ℤ)∣a-1∧(sd2 Q*(p:ℤ))∣sd2 Q*k:=by
    obtain ⟨E0,E1,E2⟩:=hBBox p hp hs h
    have H:=Hinc p hp (Or.inl h)
    have HA:(p:ℤ)∣a-1:=by simpa [E0,E1] using hra p H
    have HK:(p:ℤ)∣k:=by simpa [E0,E2] using hrk p H
    exact ⟨HA,full_B_precision _ _ _ HK⟩
  refine ⟨a,k,ha,hG,hbad,hSmall,hEarly',hB',S,HS0,HS1,Hinc,?_,?_⟩
  · intro p hp hS0 hS
    exact hbox p hp hS0 a k (hra p hS) (hrk p hS)
  · intro p hp hs0
    letI:Fact p.Prime:=⟨hp⟩
    by_cases hS:p∈S
    · exact (hbox p hp hs0 a k (hra p hS) (hrk p hS)).2.2
    · have hL:p∉finiteBad L:=fun H=>hS (Finset.mem_union_right _ H)
      have H3:(3:ZMod p)≠0:=by
        intro E
        have H:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast E)
        have HH:=Nat.le_of_dvd (by decide:0<3) H
        have :=hLarge p hp hs0
        omega
      have H4:(4:ZMod p)≠0:=by
        intro E
        have H:p∣4:=(ZMod.natCast_eq_zero_iff 4 p).1 (by exact_mod_cast E)
        have HH:=Nat.le_of_dvd (by decide:0<4) H
        have :=hLarge p hp hs0
        omega
      have H1:(Q 0:ZMod p)+Q 2≠0:=by simpa only [s,sd2,Int.cast_add] using outside_cast_ne L s (by simp [L]) hB p hp hL
      have H2:(Q 1:ZMod p)+Q 4≠0:=by simpa only [Int.cast_add] using outside_cast_ne L (Q 1+Q 4) (by simp [L]) hv p hp hL
      have H5:((Q 0:ZMod p)+Q 2)*((Q 0:ZMod p)-Q 2)^2+((Q 1:ZMod p)+Q 4)*((Q 1:ZMod p)-Q 4)^2≠0:=by
        simpa only [k0,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow] using outside_cast_ne L k0 (by simp [L]) hK p hp hL
      have H6:(Q 1:ZMod p)+Q 4-Q 3≠0:=by
        simpa only [Int.cast_add,Int.cast_sub] using outside_cast_ne L (Q 1+Q 4-Q 3) (by simp [L]) hExtra p hp hL
      exact outside_actual_raw Q a k S hp hS H1 H2 H5 H3 H4 H6 hnew
#print axioms select
end D5AtlasRawSecondGlobal

