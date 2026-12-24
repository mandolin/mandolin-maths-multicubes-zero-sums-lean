import RR1296D4B2ActualNormSign
namespace RR1296D4B2ActualEllipticBlock
open Polynomial
theorem elliptic_derivative_Bezout (A B k : ℤ) (hc : IsCoprime A B) (h6 : (6:ℤ)∣B) (hk : k=4∨k=16) :
    IsCoprime (3*A^2*B) (2*k*B^3-A^3) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
  letI : Fact p.Prime := ⟨hp⟩
  have HH : (p:ℤ)∣(Int.gcd (3*A^2*B) (2*k*B^3-A^3):ℤ) := Int.natCast_dvd_natCast.mpr hpd
  have H1 := (CharP.intCast_eq_zero_iff (ZMod p) p (3*A^2*B)).mpr (HH.trans (Int.gcd_dvd_left _ _))
  have H2 := (CharP.intCast_eq_zero_iff (ZMod p) p (2*k*B^3-A^3)).mpr (HH.trans (Int.gcd_dvd_right _ _))
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat] at H1 H2
  obtain ⟨a,b,e⟩ := hc
  have E := congrArg (Int.castRingHom (ZMod p)) e
  simp only [map_add,map_mul,map_one] at E
  change (a:ZMod p)*(A:ZMod p)+(b:ZMod p)*(B:ZMod p)=1 at E
  have hB0 : (B:ZMod p)≠0 := by
    intro eB
    rw [eB,zero_pow (by decide : 3≠0),mul_zero,zero_sub,neg_eq_zero] at H2
    have eA : (A:ZMod p)=0 := by by_contra ha; exact (pow_ne_zero 3 ha) H2
    rw [eA,eB,mul_zero,mul_zero,zero_add] at E
    exact zero_ne_one E
  have h2B : (2:ZMod p)≠0 := by
    intro e2
    obtain ⟨D,hD⟩ := h6
    apply hB0
    rw [hD]
    push_cast
    have h60 : (6:ZMod p)=0 := by rw [show (6:ZMod p)=2*3 by norm_num,e2,zero_mul]
    rw [h60,zero_mul]
  have h3B : (3:ZMod p)≠0 := by
    intro e3
    obtain ⟨D,hD⟩ := h6
    apply hB0
    rw [hD]
    push_cast
    have h60 : (6:ZMod p)=0 := by rw [show (6:ZMod p)=2*3 by norm_num,e3,mul_zero]
    rw [h60,zero_mul]
  have hA0 : (A:ZMod p)≠0 := by
    intro eA
    rw [eA,zero_pow (by decide : 3≠0),sub_zero] at H2
    have hk0 : (k:ZMod p)≠0 := by
      rcases hk with rfl|rfl
      · have E2 : ((4:ℤ):ZMod p)=2^2 := by norm_num
        rw [E2];exact pow_ne_zero _ h2B
      · have E2 : ((16:ℤ):ZMod p)=2^4 := by norm_num
        rw [E2];exact pow_ne_zero _ h2B
    exact (mul_ne_zero (mul_ne_zero h2B hk0) (pow_ne_zero 3 hB0)) H2
  exact (mul_ne_zero (mul_ne_zero h3B (pow_ne_zero 2 hA0)) hB0) H1

theorem actual_block_integer_witness (r d t0 A B b C k : ℤ) (hr : r≠0) (hB : B=d*b^2)
    (hcurve : C^2=A^3+k*B^3) (hc : IsCoprime A B) (h6 : (6:ℤ)∣B) (hk : k=4∨k=16)
    (hodd : Odd t0) (hd8 : (8:ℤ)∣d-1) (hrt : r∣d-t0^2) (hr4 : IsCoprime 4 r) (hrb : r∣b) :
    ∃ m N P Y Z L Q : ℤ,
      2*m-1=t0 ∧ t0^2+r*(4*N)=d ∧ r*P=A*b ∧ Y=C ∧ r*Z=d*b^3 ∧
      3*r^2*d*(L*P^2+k*Q*Z^2)-Y^2*Q=1 ∧ r^2*d*(P^3+k*Z^3)-Y^2*Z=0 := by
  obtain ⟨a,ha⟩ := hodd
  obtain ⟨j,hj⟩ := hd8
  have h4 : (4:ℤ)∣d-t0^2 := by
    refine ⟨2*j-a^2-a,?_⟩
    linear_combination hj-(t0+2*a+1)*ha
  obtain ⟨N,hN⟩ := hr4.mul_dvd h4 hrt
  obtain ⟨B0,hB0⟩ := hrb
  obtain ⟨L,Q,hLQ⟩ := elliptic_derivative_Bezout A B k hc h6 hk
  refine ⟨a+1,N,A*B0,C,d*r^2*B0^3,L,Q,?_,?_,?_,rfl,?_,?_,?_⟩
  · omega
  · linear_combination -hN
  · linear_combination -A*hB0
  · rw [hB0]; ring
  · have E : 3*r^2*d*(L*(A*B0)^2+k*Q*(d*r^2*B0^3)^2)-C^2*Q=1 := by
      rw [hB0] at hB
      rw [hB] at hLQ hcurve
      linear_combination hLQ-Q*hcurve
    exact E
  · apply mul_left_cancel₀ hr
    rw [mul_zero]
    have hB1 : B=d*(r*B0)^2 := hB0 ▸ hB
    rw [hB1] at hcurve
    linear_combination -d*(r*B0)^3*hcurve
#print axioms elliptic_derivative_Bezout
#print axioms actual_block_integer_witness
end RR1296D4B2ActualEllipticBlock


