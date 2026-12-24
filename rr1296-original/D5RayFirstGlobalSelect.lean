import D5RayFirstSelect
namespace D5RayFirstGlobalSelect
open D5RaySelectionInterface D5RayNormLattice D5RayFirstGlobalWitness D5RayFirstSelectedOutside D5RayFirstSelect D5RayFirstResidue D5RayDiscriminantNonzero D5RayFinitePrimeSet

/-- On the same given primitive integer P, a single selected integer
    center satisfies all p≥5 simultaneously. The sole deep selection
    input is the explicitly declared FiveRaySelectionLaw. -/
theorem select_first_center (law:FiveRaySelectionLaw)(x y w l z:ℤ)(c:Fin 5→ℤ)
    (hC:x^3+y^3+w^3+l^3+z^3=0)(hPrim:∑ i,c i*(![x,y,w,l,z]:Fin 5→ℤ) i=1)
    (hu:x+y≠0)(hv:w+l≠0)(hs:x+y+w+l≠0)(hyw:y+w≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)(bad:Finset ℚ):
    ∃ a b:ℤ,a≠0∧G (A1 x y w) (B1 x y w l) (C1 x w l) a b≠0∧((b:ℚ)/a)∉bad∧
      ∃ S:Finset ℕ,
      (∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
        5≤p→p∈S→∃ s:ℚ_[p],s≠0∧∃ P:Fin 5→ℤ_[p],
           D5RayFirstAxisRoute.Good (fun i=>PadicInt.toZMod (P i))∧
           ∀ i,(YInt x y w l z a b i:ℚ_[p])=s*(P i:ℚ_[p])) ∧
      (∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
        5≤p→p∉S→FirstAt (fun i=>(YInt x y w l z a b i:ZMod p))):=by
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
    dsimp [N]
    rw [Hd]
    push_cast
    simpa only [s,Int.cast_add] using hNQ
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
  let L:List ℤ:=[6*A*d*s,N.num,N.den,x+y,w+l,s,k,s^3+4*z^3]
  let S:=finiteBad L
  obtain ⟨ar,br,e,hbox⟩:=first_inside_boxes x y w l z c hC hPrim hu hv hK
  obtain ⟨a,b,ha,hG,hbad,hra,hrb,hnew⟩:=law A B C z s S e (fun p=>ar p) (fun p=>br p) bad hA hd hs ⟨(-4/3:ℚ)/(s:ℚ)^2,ht,hN⟩
    (all_prime L)
    (fun p hp h=>includes_divisor L (6*A*d*s) (by simp [L]) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) hd) hs) p hp h)
    (by intro p hp;change (p∣N.num.natAbs∨p∣N.den)→p∈S;intro h
        rcases h with H|H
        · exact includes_divisor L N.num (by simp [L]) hnum p hp H
        · exact includes_divisor L (N.den:ℤ) (by simp [L]) hden p hp (by simpa using H))
  refine ⟨a,b,ha,hG,hbad,S,?_,?_⟩
  · intro p hp h5 hS
    exact hbox p hp h5 a b (hra p hS) (hrb p hS)
  · intro p hp h5 hS
    letI:Fact p.Prime:=⟨hp⟩
    have H2:(2:ZMod p)≠0:=by
      intro E
      have H:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast E)
      have HH:=Nat.le_of_dvd (by decide:0<2) H
      omega
    have H1:(x:ZMod p)+y≠0:=by simpa only [Int.cast_add] using outside_cast_ne L (x+y) (by simp [L]) hu p hp hS
    have H2':(w:ZMod p)+l≠0:=by simpa only [Int.cast_add] using outside_cast_ne L (w+l) (by simp [L]) hv p hp hS
    have H3:(x:ZMod p)+y+((w:ZMod p)+l)≠0:=by simpa only [s,Int.cast_add,add_assoc] using outside_cast_ne L s (by simp [L]) hs p hp hS
    have H4:((x:ZMod p)+y)*((x:ZMod p)-y)^2+((w:ZMod p)+l)*((w:ZMod p)-l)^2≠0:=by
      simpa only [k,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow] using outside_cast_ne L k (by simp [L]) hK p hp hS
    have H5:((x:ZMod p)+y+w+l)^3+4*(z:ZMod p)^3≠0:=by
      simpa only [s,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using outside_cast_ne L (s^3+4*z^3) (by simp [L]) hdisc p hp hS
    exact outside_actual x y w l z a b S hp hS hC H2 H1 H2' H3 H4 H5 hnew
#print axioms select_first_center
end D5RayFirstGlobalSelect
