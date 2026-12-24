import RR1296D3KummerListCoeffShapes
namespace RR1296D3KummerBezout
open Polynomial

theorem nat_mod_cast (a b:Nat)(h:a%100049=b): (a:F)=(b:F) := by
 have hc := cast_remainder (fun j:Nat => (j:F)) (fun a b=>Nat.cast_add a b)
  (fun a b=>Nat.cast_mul a b) zero_mul add_zero 100049 a (ZMod.natCast_self 100049)
 exact hc.symm.trans (congrArg (fun j:Nat => (j:F)) h)

theorem q_numeric_coeffs :
 (42704:F)^2=38493 ∧
 ((2:F)+2*42704+42704^2)=23854 ∧
 ((4:F)+2*42704+42704^2)=23856 ∧
 2*((42704:F)+42704^2)=62345 ∧
 -(23854:F)=76195 ∧ -(62345:F)=37704 := by
 have h0 := nat_mod_cast (42704^2) 38493 (by decide)
 have h1 := nat_mod_cast (2+2*42704+42704^2) 23854 (by decide)
 have h2 := nat_mod_cast (4+2*42704+42704^2) 23856 (by decide)
 have h3 := nat_mod_cast (2*(42704+42704^2)) 62345 (by decide)
 have hm1 : (23854+76195:Nat)=100049 := by decide
 have hm3 : (62345+37704:Nat)=100049 := by decide
 have hz1 : (23854:F)+76195=0 := calc
  _ = (((23854+76195:Nat)):F) := by rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat]
  _ = ((100049:Nat):F) := congrArg (fun j:Nat => (j:F)) hm1
  _ = 0 := ZMod.natCast_self 100049
 have hz3 : (62345:F)+37704=0 := calc
  _ = (((62345+37704:Nat)):F) := by rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat]
  _ = ((100049:Nat):F) := congrArg (fun j:Nat => (j:F)) hm3
  _ = 0 := ZMod.natCast_self 100049
 have hn1 : -(23854:F)=76195 := neg_eq_of_add_eq_zero_right hz1
 have hn3 : -(62345:F)=37704 := neg_eq_of_add_eq_zero_right hz3
 exact ⟨by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h0,
 by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h1,
 by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h2,
 by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h3,hn1,hn3⟩

theorem q_literal_two :
 q2Literal (42704:F) 6=listPoly [38493,23854,23856,62345,2] ∧
 q2Literal (42704:F) 7=listPoly [38493,76195,23856,37704,2] := by
 obtain ⟨h0,h1,h2,h3,hn1,hn3⟩ := q_numeric_coeffs
 refine ⟨?_,?_⟩
 · rw [list5]
   change C (2:F)*X^4+C ((2:F)*(1:F)^3*(42704+42704^2))*X^3+C ((1:F)^2*(4+2*42704+42704^2))*X^2+C ((1:F)*(2+2*42704+42704^2))*X+C ((42704:F)^2)=_
   rw [one_pow,mul_one,one_pow,one_mul,one_mul,h3,h2,h1,h0]
   simp only [Nat.cast_ofNat]
 · rw [list5]
   change C (2:F)*X^4+C ((2:F)*(-1:F)^3*(42704+42704^2))*X^3+C ((-1:F)^2*(4+2*42704+42704^2))*X^2+C ((-1:F)*(2+2*42704+42704^2))*X+C ((42704:F)^2)=_
   have hneg3 : (-1:F)^3 = -1 := by rw [pow_succ,neg_one_sq,one_mul]
   rw [hneg3,mul_neg_one,neg_mul,h3,hn3,neg_one_sq,one_mul,h2,neg_one_mul,h1,hn1,h0]
   simp only [Nat.cast_ofNat]

theorem sample_q2_literal (i:Nat)(hi:i<8):
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 q2Literal (42704:F) c.fixed=listPoly c.q := by
 obtain ⟨hp,hm⟩ := q_literal_two
 have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
 rcases h with h|h|h|h|h|h|h|h
 · subst i; exact hp
 · subst i; exact hm
 · subst i; exact hp
 · subst i; exact hm
 · subst i; exact hp
 · subst i; exact hm
 · subst i; exact hp
 · subst i; exact hm
#print axioms nat_mod_cast
#print axioms q_numeric_coeffs
#print axioms q_literal_two
#print axioms sample_q2_literal
end RR1296D3KummerBezout

