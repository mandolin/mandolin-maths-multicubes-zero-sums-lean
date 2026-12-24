import D5OutsidePhase
namespace D5RationalIntegral
open D5ActualCommonScale

theorem rational_integral_outside_den (p:PrimePlace)(a:ℚ)(h:¬p.val∣a.den):
    (a:LF p)∈PadicInt.subring p.val:=by
  change ‖(a:LF p)‖≤1
  by_cases ha:a=0
  · simp [ha]
  · have hv:0≤Padic.valuation (a:LF p):=by
      rw [Padic.valuation_ratCast,padicValRat]
      rw [padicValNat.eq_zero_of_not_dvd h]
      simp
    exact (Padic.norm_le_one_iff_val_nonneg (a:LF p)).2 hv

theorem rational_all_p_integral (a:ℚ)(h:∀ p:PrimePlace,(a:LF p)∈PadicInt.subring p.val):
    ∃ z:ℤ,(z:ℚ)=a:=by
  by_cases hden:a.den=1
  · exact ⟨a.num,Rat.coe_int_num_of_den_eq_one hden⟩
  · obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hden
    let q:PrimePlace:=⟨p,hp⟩
    letI : Fact q.val.Prime:=⟨q.property⟩
    have hn:¬p∣a.num.natAbs:=by
      intro H
      have HH:=Nat.dvd_gcd H hd
      rw [a.reduced.gcd_eq_one] at HH
      exact hp.not_dvd_one HH
    have hnum:padicValInt p a.num=0:=by
      unfold padicValInt
      exact padicValNat.eq_zero_of_not_dvd hn
    have hpd:0<padicValNat p a.den:=by
      by_contra! H
      have E:padicValNat p a.den=0:=by omega
      rcases (padicValNat.eq_zero_iff.1 E) with H'|H'|H'
      · exact hp.ne_one H'
      · exact a.den_nz H'
      · exact H' hd
    have HH:‖(a:LF q)‖≤1:=h q
    have hv:=(Padic.norm_le_one_iff_val_nonneg (a:LF q)).1 HH
    rw [Padic.valuation_ratCast,padicValRat] at hv
    change 0≤(padicValInt p a.num:ℤ)-(padicValNat p a.den:ℤ) at hv
    rw [hnum] at hv
    omega

#print axioms rational_integral_outside_den
#print axioms rational_all_p_integral
end D5RationalIntegral

