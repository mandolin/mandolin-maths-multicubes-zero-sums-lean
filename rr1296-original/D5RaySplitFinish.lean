import D5RaySplitReconstruct
namespace D5RaySplitFinish
open D5RaySplitReconstruct D5RayBadRatio D5RayIntegerCoset D5RayNormLattice D5RaySelectionInterface D5RayOriginalMonic Polynomial
/-- Outputs of the two actual selected-coordinate theorems, over the
same original pair and the same modulus, give full split fiveray
conclusion. Both exact source square witnesses remain attached to their
own fresh rational prime; no mixing them or normalizing the pair. -/
theorem finish_split (A B C s a b sn sd:ℤ)(S:Finset ℕ)(e:ℕ→ℕ)(ar br:ℕ→ℤ)(bad:Finset ℚ)
    (hD:s^2=B^2-4*A*C)
    (hBoxA:∀q∈S,((q^e q:ℕ):ℤ)∣a-ar q)(hBoxB:∀q∈S,((q^e q:ℕ):ℤ)∣b-br q)
    (I J p q:ℕ)(hp:p.Prime)(hq:q.Prime)(hne:p≠q)(hpS:p∉S)(hqS:q∉S)
    (hI:∀r:ℕ,r.Prime → (r ∣ I) → r∈S)(hJ:∀r:ℕ,r.Prime → (r ∣ J) → r∈S)
    (hNp:¬p∣(4*A).natAbs)(hNq:¬q∣(4*A).natAbs)(hEx:p∉excluded A B C bad)
    (Hplus:letI:Fact p.Prime:=⟨hp⟩
      ∃x:ℤ,x≠0∧4*A*s*(modulus S e:ℤ)∣x-(2*A*a+(B+s)*b)∧x.natAbs=I*p∧
        ∃v:AdjoinRoot (Polynomial.C (4:ZMod p)*X^3+1),IsUnit v∧v^2=
          AdjoinRoot.mk (Polynomial.C (4:ZMod p)*X^3+1)
            (Polynomial.C (-4/3:ZMod p)*(Polynomial.C ((sn:ZMod p)/(sd:ZMod p))-X)))
    (Hminus:letI:Fact q.Prime:=⟨hq⟩
      ∃y:ℤ,y≠0∧4*A*s*(modulus S e:ℤ)∣y-(2*A*a+(B-s)*b)∧y.natAbs=J*q∧
        ∃v:AdjoinRoot (Polynomial.C (4:ZMod q)*X^3+1),IsUnit v∧v^2=
          AdjoinRoot.mk (Polynomial.C (4:ZMod q)*X^3+1)
            (Polynomial.C (-4/3:ZMod q)*(Polynomial.C ((sn:ZMod q)/(sd:ZMod q))-X))):
    ∃a' b':ℤ,a'≠0∧G A B C a' b'≠0∧((b':ℚ)/a')∉bad∧
      (∀r∈S,((r^e r:ℕ):ℤ)∣a'-ar r)∧
      (∀r∈S,((r^e r:ℕ):ℤ)∣b'-br r)∧NewPrimeRay A B C a' b' sn sd S:=by
  obtain ⟨x,hx,hxB,hxN,hxSq⟩:=Hplus
  obtain ⟨y,hy,hyB,hyN,hySq⟩:=Hminus
  let M:ℤ:=modulus S e
  obtain ⟨a',b',ha',hb',_,_,hG,hpG,hp2,hqG,hq2,hU⟩:=
    recover_split A B C s a b M x y I J p q S hD hx hy hxB hyB hxN hyN hp hq hne hpS hqS hI hJ hNp hNq
  obtain ⟨ha,hBad⟩:=avoids_bad A B C a' b' bad p hp hEx hG hpG hp2
  refine ⟨a',b',ha,hG,hBad,?_,?_,?_⟩
  · intro r hr
    have H:((r^e r:ℕ):ℤ)∣M:=by dsimp [M];exact_mod_cast modulus_dvd S e r hr
    have H0:=dvd_add (H.trans ha') (hBoxA r hr)
    rwa [sub_add_sub_cancel] at H0
  · intro r hr
    have H:((r^e r:ℕ):ℤ)∣M:=by dsimp [M];exact_mod_cast modulus_dvd S e r hr
    have H0:=dvd_add (H.trans hb') (hBoxB r hr)
    rwa [sub_add_sub_cancel] at H0
  · intro r hr hrS hrG
    rcases hU r hr hrS hrG with H|H
    · subst r
      letI : Fact p.Prime:=⟨hp⟩
      have H4:(4:ZMod p)≠0:=by
        intro H
        have H0:p∣(4:ℤ).natAbs:=cast_zero_to_div p 4 (by simpa using H)
        exact hNp (by rw [Int.natAbs_mul];exact dvd_mul_of_dvd_left H0 _)
      exact ⟨hp2,original_to_monic H4 _ _ hxSq⟩
    · subst r
      letI : Fact q.Prime:=⟨hq⟩
      have H4:(4:ZMod q)≠0:=by
        intro H
        have H0:q∣(4:ℤ).natAbs:=cast_zero_to_div q 4 (by simpa using H)
        exact hNq (by rw [Int.natAbs_mul];exact dvd_mul_of_dvd_left H0 _)
      exact ⟨hq2,original_to_monic H4 _ _ hySq⟩
#print axioms finish_split
end D5RaySplitFinish
