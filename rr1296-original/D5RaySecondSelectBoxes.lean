import D5RaySecondGlobalWitness
namespace D5RaySecondSelectBoxes
open D5RaySecondGlobalWitness D5RayFirstResidue D5RaySecondResidue D5RayMove

theorem second_inside_boxes (Q:Fin 5→ℤ)
    (HQ:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
       5≤p→FirstAt (fun i=>(Q i:ZMod p))):
    ∃ ar br e:ℕ→ℕ,∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→∀ a b:ℤ,
      (((p^e p:ℕ):ℤ)∣a-(ar p:ℤ))→(((p^e p:ℕ):ℤ)∣b-(br p:ℤ))→
      SecondAt (fun i=>((secondW Q a b i:ℤ):ZMod p)):=by
  classical
  have H (p:ℕ):∃ a b n:ℕ,∀ (hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→∀ a' b':ℤ,
      (((p^n:ℕ):ℤ)∣a'-(a:ℤ))→(((p^n:ℕ):ℤ)∣b'-(b:ℤ))→
      SecondAt (fun i=>((secondW Q a' b' i:ℤ):ZMod p)):=by
    by_cases hpp:p.Prime∧5≤p
    · letI:Fact p.Prime:=⟨hpp.1⟩
      obtain ⟨a,b,F⟩:=second_box_actual Q p hpp.1 hpp.2 (HQ p hpp.1 hpp.2)
      refine ⟨a.val,b.val,1,?_⟩
      intro hp h5 a' b' ha hb
      have EA:((a':ZMod p))=(a.val:ℕ):=by
        rw [←Int.cast_natCast]
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
        apply dvd_neg.mp
        simpa only [pow_one,neg_sub] using ha
      have EB:((b':ZMod p))=(b.val:ℕ):=by
        rw [←Int.cast_natCast]
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
        apply dvd_neg.mp
        simpa only [pow_one,neg_sub] using hb
      rw [ZMod.natCast_zmod_val] at EA EB
      exact F a' b' EA EB
    · refine ⟨0,0,0,?_⟩
      intro hp h5
      exact (hpp ⟨hp,h5⟩).elim
  choose ar br e h using H
  exact ⟨ar,br,e,h⟩
#print axioms second_inside_boxes
end D5RaySecondSelectBoxes
