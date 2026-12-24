import D5RaySecondSelectBoxes
import D5RaySecondDiscriminant
import D5RayFinitePrimeSet
namespace D5RaySecondGlobalSelect
open D5RaySelectionInterface D5RayNormLattice D5RaySecondSelectedOutside D5RaySecondSelectBoxes D5RaySecondDiscriminant D5RayFinitePrimeSet D5RayFirstResidue D5RaySecondResidue D5RayMove

theorem select_second_center (law:FiveRaySelectionLaw)(Q:Fin 5→ℤ)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0)
    (hB:sd2 Q≠0)(hA:A2 Q≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)
    (HQ:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→FirstAt (fun i=>(Q i:ZMod p)))(bad:Finset ℚ):
    ∃ a b:ℤ,a≠0∧G (A2 Q) (B2 Q) (C2 Q) a b≠0∧((b:ℚ)/a)∉bad∧
      ∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
        5≤p→SecondAt (fun i=>((secondW Q a b i:ℤ):ZMod p)):=by
  let A:=A2 Q
  let B:=B2 Q
  let C:=C2 Q
  let D:=B^2-4*A*C
  let s:=sd2 Q
  let t:=sn2 Q
  let k:ℤ:=(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2
  let N:ℚ:=(-4/3:ℚ)^3*(((t:ℚ)/s)^3+1/4)
  obtain ⟨hd,hN⟩:=second_square_class Q hC hB
  have h0:(-4/3:ℚ)/(s:ℚ)^2≠0:=div_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hB))
  have hN0:N≠0:=by change N=(D:ℚ)*((-4/3:ℚ)/(s:ℚ)^2)^2 at hN;rw [hN];exact mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ h0)
  have hnum:N.num≠0:=by intro E;apply hN0;exact Rat.num_eq_zero.mp E
  have hden:(N.den:ℤ)≠0:=by exact_mod_cast N.den_nz
  let L:List ℤ:=[6*A*D*s,N.num,N.den,Q 1+Q 4,k,s]
  let S:=finiteBad L
  obtain ⟨ar,br,e,hbox⟩:=second_inside_boxes Q HQ
  obtain ⟨a,b,ha,hG,hbad,hra,hrb,hnew⟩:=law A B C t s S e (fun p=>ar p) (fun p=>br p) bad hA hd hB ⟨(-4/3:ℚ)/(s:ℚ)^2,h0,hN⟩
    (all_prime L)
    (fun p hp h=>includes_divisor L (6*A*D*s) (by simp [L]) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) hd) hB) p hp h)
    (by intro p hp;change (p∣N.num.natAbs∨p∣N.den)→p∈S;intro h
        rcases h with H|H
        · exact includes_divisor L N.num (by simp [L]) hnum p hp H
        · exact includes_divisor L (N.den:ℤ) (by simp [L]) hden p hp (by simpa using H))
  refine ⟨a,b,ha,hG,hbad,?_⟩
  intro p hp h5
  letI:Fact p.Prime:=⟨hp⟩
  by_cases hS:p∈S
  · exact hbox p hp h5 a b (hra p hS) (hrb p hS)
  · have H3:(3:ZMod p)≠0:=by
      intro E
      have H:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast E)
      have HH:=Nat.le_of_dvd (by decide:0<3) H
      omega
    have H4:(4:ZMod p)≠0:=by
      intro E
      have H:p∣4:=(ZMod.natCast_eq_zero_iff 4 p).1 (by exact_mod_cast E)
      have HH:=Nat.le_of_dvd (by decide:0<4) H
      omega
    have H1:(Q 0:ZMod p)+Q 2≠0:=by simpa only [s,sd2,Int.cast_add] using outside_cast_ne L s (by simp [L]) hB p hp hS
    have H2:(Q 1:ZMod p)+Q 4≠0:=by simpa only [Int.cast_add] using outside_cast_ne L (Q 1+Q 4) (by simp [L]) hv p hp hS
    have H5:((Q 0:ZMod p)+Q 2)*((Q 0:ZMod p)-Q 2)^2+((Q 1:ZMod p)+Q 4)*((Q 1:ZMod p)-Q 4)^2≠0:=by
      simpa only [k,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow] using outside_cast_ne L k (by simp [L]) hK p hp hS
    exact outside_actual Q a b S hp hS H1 H2 H5 H3 H4 hnew
#print axioms select_second_center
end D5RaySecondGlobalSelect
