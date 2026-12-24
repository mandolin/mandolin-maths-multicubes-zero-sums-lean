import D5RayFirstSelectedOutside
import D5RayDiscriminantNonzero
import D5RayFinitePrimeSet
namespace D5RayFirstSelect
open D5RaySelectionInterface D5RayNormLattice D5RayFirstGlobalWitness D5RayFirstSelectedOutside D5RayFirstIntegerBox D5RayFirstResidue D5RayMove D5RayDiscriminantNonzero
/-- All local integer boxes are simultaneously specified before the
    deep external ray selection, on one and the same primitive P. -/
theorem first_inside_boxes (x y w l z:ℤ)(c:Fin 5→ℤ)
    (hC:x^3+y^3+w^3+l^3+z^3=0)(hPrim:∑ i,c i*(![x,y,w,l,z]:Fin 5→ℤ) i=1)
    (hu:x+y≠0)(hv:w+l≠0)(hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0):
    ∃ ar br e:ℕ→ℕ,∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→∀ a b:ℤ,
      (((p^e p:ℕ):ℤ)∣a-(ar p:ℤ))→(((p^e p:ℕ):ℤ)∣b-(br p:ℤ))→
      ∃ s:ℚ_[p],s≠0∧∃ P:Fin 5→ℤ_[p],
       D5RayFirstAxisRoute.Good (fun i=>PadicInt.toZMod (P i)) ∧
       ∀ i,(YInt x y w l z a b i:ℚ_[p])=s*(P i:ℚ_[p]):=by
  classical
  have H (p:ℕ):∃ a b n:ℕ,∀ (hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→∀ a' b':ℤ,
      (((p^n:ℕ):ℤ)∣a'-(a:ℤ))→(((p^n:ℕ):ℤ)∣b'-(b:ℤ))→
      ∃ s:ℚ_[p],s≠0∧∃ P:Fin 5→ℤ_[p],
       D5RayFirstAxisRoute.Good (fun i=>PadicInt.toZMod (P i)) ∧
       ∀ i,(YInt x y w l z a' b' i:ℚ_[p])=s*(P i:ℚ_[p]):=by
    by_cases hpp:p.Prime∧5≤p
    · letI:Fact p.Prime:=⟨hpp.1⟩
      have h2:(2:ZMod p)≠0:=by
        intro E
        have HH:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast E)
        have HH':p≤2:=Nat.le_of_dvd (by decide) HH
        omega
      have h3:(3:ZMod p)≠0:=by
        intro E
        have HH:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast E)
        have HH':p≤3:=Nat.le_of_dvd (by decide) HH
        omega
      obtain ⟨a,b,n,F⟩:=actual_integer_box (p:=p) x y w l z c hC hPrim hu hv hK h2 h3
      refine ⟨a,b,n,?_⟩
      intro hp h5 a' b' ha hb
      have EA:((a':ZMod (p^n)))=a:=by
        rw [←Int.cast_natCast]
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_neg.mp (by simpa only [neg_sub] using ha))
      have EB:((b':ZMod (p^n)))=b:=by
        rw [←Int.cast_natCast]
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_neg.mp (by simpa only [neg_sub] using hb))
      exact F a' b' EA EB
    · refine ⟨0,0,0,?_⟩
      intro hp h5
      exact (hpp ⟨hp,h5⟩).elim
  choose ar br e h using H
  exact ⟨ar,br,e,h⟩
#print axioms first_inside_boxes
end D5RayFirstSelect
