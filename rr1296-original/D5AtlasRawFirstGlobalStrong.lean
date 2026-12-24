import D5AtlasRawFirstBoxesInt
import D5AtlasRawFirstSelected
import D5RayFirstGlobalSelect
namespace D5AtlasRawFirstGlobalStrong
open D5RaySelectionInterface D5RayNormLattice D5RayFirstGlobalWitness D5RayFirstSelectedOutside
open D5RayMove D5RayDiscriminantNonzero D5RayFinitePrimeSet D5AtlasRawAxes D5AtlasRawFirstSelected
/-- Actual first raw global center conditionally selected under the
    deep ray law. The local box functions are those chosen from
    first_boxes for this SAME P0, not an independent normalized P. -/
theorem select (law:FiveRaySelectionLaw)(x y w l z d0:ℤ)(S0:Finset ℕ)
    (hS0:∀ p∈S0,p.Prime)(hLarge:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hC:x^3+y^3+w^3+l^3+z^3=0)(hd0:d0≠0)
    (hu:x+y≠0)(hv:w+l≠0)(hs:x+y+w+l≠0)(hyw:y+w≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)
    (es:ℕ→ℕ)(ars brs:ℕ→ℤ)(e0 e:ℕ→ℕ)(ar br:ℕ→ℤ)
    (hsmall:∀ p∈S0,e p=es p∧ar p=ars p∧br p=brs p)
    (hAxisBox:∀ p:ℕ,p.Prime→p∉S0→p∣d0.natAbs→e p=e0 p∧ar p=1∧br p=0)
    (hbox:∀ p:ℕ,∀ hp:p.Prime,p∉S0→∀ a b:ℤ,
      (((p^e p:ℕ):ℤ)∣a-ar p)→(((p^e p:ℕ):ℤ)∣b-br p)→
      letI:Fact p.Prime:=⟨hp⟩
      let P:Fin 5→ZMod p:=![x,y,w,l,z]
      let Q:=rawFirst P (a:ZMod p) (b:ZMod p)
      rawD P (a:ZMod p) (b:ZMod p)≠0∧Q 0+Q 2≠0∧(Q 1+Q 3≠0∨Q 0-Q 2≠0))(bad:Finset ℚ):
    ∃ a b:ℤ,a≠0∧G (A1 x y w) (B1 x y w l) (C1 x w l) a b≠0∧((b:ℚ)/a)∉bad∧
      (∀ p∈S0,(((p^es p:ℕ):ℤ)∣a-ars p)∧(((p^es p:ℕ):ℤ)∣b-brs p))∧
      (∀ p:ℕ,p.Prime→p∉S0→p∣d0.natAbs→(((p^e0 p:ℕ):ℤ)∣a-1)∧(((p^e0 p:ℕ):ℤ)∣b))∧
      ∃ S:Finset ℕ,S0⊆S∧
      (∀ p:ℕ,p.Prime→p∣d0.natAbs→p∈S)∧
      (∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∈S→
        letI:Fact p.Prime:=⟨hp⟩
        let P:Fin 5→ZMod p:=![x,y,w,l,z]
        let Q:=rawFirst P (a:ZMod p) (b:ZMod p)
        rawD P (a:ZMod p) (b:ZMod p)≠0∧Q 0+Q 2≠0∧(Q 1+Q 3≠0∨Q 0-Q 2≠0))∧
      (∀ p:ℕ,∀ hp:p.Prime,p∉S0→
        letI:Fact p.Prime:=⟨hp⟩
        RawAt (![x,y,w,l,z]:Fin 5→ZMod p) (a:ZMod p) (b:ZMod p))∧
      (∀ p:ℕ,∀ hp:p.Prime,p∉S0→
        letI:Fact p.Prime:=⟨hp⟩
        let P:Fin 5→ZMod p:=![x,y,w,l,z]
        rawD P (a:ZMod p) (b:ZMod p)=0→
        (a:ZMod p)≠0∧(b:ZMod p)≠0∧(a:ZMod p)+(b:ZMod p)≠0∧
        (a:ZMod p)-(b:ZMod p)≠0∧rawJ P (a:ZMod p) (b:ZMod p)≠0):=by
  let A:=A1 x y w
  let B:=B1 x y w l
  let C:=C1 x w l
  let d:=B^2-4*A*C
  let s:=x+y+w+l
  let k:ℤ:=(x+y)*(x-y)^2+(w+l)*(w-l)^2
  let N:ℚ:=(-4/3:ℚ)^3*(((z:ℚ)/s)^3+1/4)
  have hA:A≠0:=mul_ne_zero hu hyw
  have hQ:(x:ℚ)^3+(y:ℚ)^3+(w:ℚ)^3+(l:ℚ)^3+(z:ℚ)^3=0:=by exact_mod_cast hC
  have hsQ:(x:ℚ)+y+w+l≠0:=by exact_mod_cast hs
  obtain ⟨hdQ,hNQ⟩:=first_square_class (x:ℚ) (y:ℚ) (w:ℚ) (l:ℚ) (z:ℚ) hQ hsQ
  have Hd:(d:ℚ)=(((x:ℚ)+y)*((x:ℚ)-y)+((w:ℚ)+l)*((w:ℚ)-l))^2-4*((x:ℚ)+y)*((y:ℚ)+w)*((w:ℚ)+l)*((x:ℚ)+l):=by
    simp [d,A,B,C,A1,B1,C1];ring
  have hd:d≠0:=by intro E;apply hdQ;rw [←Hd,E,Int.cast_zero]
  have hN:N=(d:ℚ)*((-4/3:ℚ)/(s:ℚ)^2)^2:=by
    dsimp [N];rw [Hd];push_cast;simpa only [s,Int.cast_add] using hNQ
  have ht:(-4/3:ℚ)/(s:ℚ)^2≠0:=div_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hs))
  have hN0:N≠0:=by rw [hN];exact mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ ht)
  have hnum:N.num≠0:=by intro E;apply hN0;exact Rat.num_eq_zero.mp E
  have hden:(N.den:ℤ)≠0:=by exact_mod_cast N.den_nz
  have hdisc:s^3+4*z^3≠0:=by
    intro E
    have Hq:(s:ℚ)^3+4*(z:ℚ)^3=0:=by exact_mod_cast E
    apply rational_noncube ((z:ℚ)/s)
    field_simp [show (s:ℚ)≠0 by exact_mod_cast hs]
    linear_combination Hq
  let L:List ℤ:=[6*A*d*s,N.num,N.den,x+y,w+l,s,k,s^3+4*z^3,d0]
  let S:=S0∪finiteBad L
  have hSprime:∀ p∈S,p.Prime:=fun p h=>(Finset.mem_union.mp h).elim (hS0 p) (all_prime L p)
  have hInc (t:ℤ)(h:t∈L)(hn:t≠0)(p:ℕ)(hp:p.Prime)(H:p∣t.natAbs):p∈S:=
    Finset.mem_union_right _ (includes_divisor L t h hn p hp H)
  obtain ⟨a,b,ha,hG,hbad,hra,hrb,hnew⟩:=law A B C z s S e ar br bad hA hd hs ⟨(-4/3:ℚ)/(s:ℚ)^2,ht,hN⟩
    hSprime
    (fun p hp h=>hInc (6*A*d*s) (by simp [L]) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) hd) hs) p hp h)
    (by intro p hp;change (p∣N.num.natAbs∨p∣N.den)→p∈S;intro H;rcases H with H|H
        · exact hInc N.num (by simp [L]) hnum p hp H
        · exact hInc (N.den:ℤ) (by simp [L]) hden p hp (by simpa using H))
  have hsmall' (p:ℕ)(h:p∈S0):(((p^es p:ℕ):ℤ)∣a-ars p)∧(((p^es p:ℕ):ℤ)∣b-brs p):=by
    obtain ⟨E0,E1,E2⟩:=hsmall p h
    have hS:p∈S:=Finset.mem_union_left _ h
    exact ⟨by simpa [E0,E1] using hra p hS,by simpa [E0,E2] using hrb p hS⟩
  have hdInc (p:ℕ)(hp:p.Prime)(h:p∣d0.natAbs):p∈S:=hInc d0 (by simp [L]) hd0 p hp h
  have hAxis' (p:ℕ)(hp:p.Prime)(h0:p∉S0)(h:p∣d0.natAbs):
      (((p^e0 p:ℕ):ℤ)∣a-1)∧(((p^e0 p:ℕ):ℤ)∣b):=by
    obtain ⟨E0,E1,E2⟩:=hAxisBox p hp h0 h
    exact ⟨by simpa [E0,E1] using hra p (hdInc p hp h),by simpa [E0,E2] using hrb p (hdInc p hp h)⟩
  refine ⟨a,b,ha,hG,hbad,hsmall',hAxis',S,Finset.subset_union_left,hdInc,?_,?_,?_⟩
  · intro p hp h0 hS
    exact hbox p hp h0 a b (hra p hS) (hrb p hS)
  · intro p hp h0
    letI:Fact p.Prime:=⟨hp⟩
    by_cases hS:p∈S
    · obtain ⟨hD,hB,hA⟩:=hbox p hp h0 a b (hra p hS) (hrb p hS)
      exact ⟨fun h=>(hD h).elim,fun h=>(hB h).elim,fun _=>hA⟩
    · have hL:p∉finiteBad L:=fun H=>hS (Finset.mem_union_right _ H)
      have h2:(2:ZMod p)≠0:=by
        intro E
        have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast E)
        have HH:=Nat.le_of_dvd (by decide:0<2) H
        have :=hLarge p hp h0
        omega
      have H1:(x:ZMod p)+y≠0:=by simpa only [Int.cast_add] using outside_cast_ne L (x+y) (by simp [L]) hu p hp hL
      have H2':(w:ZMod p)+l≠0:=by simpa only [Int.cast_add] using outside_cast_ne L (w+l) (by simp [L]) hv p hp hL
      have H3:(x:ZMod p)+y+((w:ZMod p)+l)≠0:=by simpa only [s,Int.cast_add,add_assoc] using outside_cast_ne L s (by simp [L]) hs p hp hL
      have H4:((x:ZMod p)+y)*((x:ZMod p)-y)^2+((w:ZMod p)+l)*((w:ZMod p)-l)^2≠0:=by
        simpa only [k,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow] using outside_cast_ne L k (by simp [L]) hK p hp hL
      have H5:((x:ZMod p)+y+w+l)^3+4*(z:ZMod p)^3≠0:=by
        simpa only [s,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using outside_cast_ne L (s^3+4*z^3) (by simp [L]) hdisc p hp hL
      exact outside_actual_raw x y w l z a b S hp hS hC h2 H1 H2' H3 H4 H5 hnew
  · intro p hp h0
    letI:Fact p.Prime:=⟨hp⟩
    dsimp only
    intro hD
    have hS:p∉S:=by
      intro H
      obtain ⟨HD,_,_⟩:=hbox p hp h0 a b (hra p H) (hrb p H)
      exact HD hD
    have hL:p∉finiteBad L:=fun H=>hS (Finset.mem_union_right _ H)
    have H1:(x:ZMod p)+y≠0:=by simpa only [Int.cast_add] using outside_cast_ne L (x+y) (by simp [L]) hu p hp hL
    have H2:(w:ZMod p)+l≠0:=by simpa only [Int.cast_add] using outside_cast_ne L (w+l) (by simp [L]) hv p hp hL
    have H3:(x:ZMod p)+y+((w:ZMod p)+l)≠0:=by simpa only [s,Int.cast_add,add_assoc] using outside_cast_ne L s (by simp [L]) hs p hp hL
    have H4:((x:ZMod p)+y)*((x:ZMod p)-y)^2+((w:ZMod p)+l)*((w:ZMod p)-l)^2≠0:=by
      simpa only [k,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow] using outside_cast_ne L k (by simp [L]) hK p hp hL
    have hpair:(a:ZMod p)≠0∨(b:ZMod p)≠0:=by
      by_contra! H
      have HG:(G A B C a b:ZMod p)=0:=by simp [G,Int.cast_add,Int.cast_mul,Int.cast_pow,H.1,H.2]
      have Hdvd:(p:ℤ)∣G A B C a b:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 HG
      have Hdvd':p∣(G A B C a b).natAbs:=by exact_mod_cast Int.natAbs_dvd_natAbs.mpr Hdvd
      have Hpair:=(new_prime_center A B C a b z s S hnew p hp hS Hdvd').1
      exact Hpair.elim (fun E=>E H.1) (fun E=>E H.2)
    have H:=first_D_zero_units ((x:ZMod p)+y) ((w:ZMod p)+l) ((x:ZMod p)-y) ((w:ZMod p)-l)
      (a:ZMod p) (b:ZMod p) H1 H2 H3 H4 hpair hD
    exact H
#print axioms select
end D5AtlasRawFirstGlobalStrong
