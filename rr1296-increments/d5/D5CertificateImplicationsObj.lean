import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
namespace D5CertificateImplications
variable {K:Type*} [Field K]

private theorem base_eq_zero {x:K} {n:Nat} (h:x^n=0) : x=0 := by
  by_contra hn
  exact (pow_ne_zero n hn) h

theorem E1_force_zero (P:Fin 5→K) (h:∀i,(P i)^2=0) : P=0 := by
  funext i
  exact base_eq_zero (h i)

theorem E2_force_zero (a b c d e:K)
    (h9:(9:K)≠0) (h16:(16:K)≠0)
    (he:e^4=0) (hA:8*a^3*b+5*a^4=0) (hB:4*a^2*b^2-a^4=0)
    (hb:16*b^4-a^4=0) (hc:16*c^4-a^4=0) (hd:d^4-a^4=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have H : 9*a^8 =
    16*a^4*(4*a^2*b^2-a^4) -
    (8*a^3*b+5*a^4)*(8*a^3*b-5*a^4) := by ring
  rw [hA,hB,mul_zero,zero_mul,sub_self] at H
  have ha : a=0 := base_eq_zero ((mul_eq_zero.mp H).resolve_left h9)
  rw [ha] at hb hc hd
  simp only [zero_pow (by decide : (4:Nat)≠0),sub_zero] at hb hc hd
  exact ⟨ha,base_eq_zero ((mul_eq_zero.mp hb).resolve_left h16),
    base_eq_zero ((mul_eq_zero.mp hc).resolve_left h16),base_eq_zero hd,base_eq_zero he⟩

theorem E3_force_zero (a b c d e:K) (ha:a^4=0) (hb:b^4=0)
    (hc:c^4=0) (hd:d^4=0) (hC:a^3+b^3+c^3+d^3+e^3=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have ha0 : a=0 := base_eq_zero ha
  have hb0 : b=0 := base_eq_zero hb
  have hc0 : c=0 := base_eq_zero hc
  have hd0 : d=0 := base_eq_zero hd
  rw [ha0,hb0,hc0,hd0] at hC
  simp at hC
  exact ⟨ha0,hb0,hc0,hd0,hC⟩

theorem two_scales_force_zero (s t u v g:Int) (x:K)
    (h:u*s+v*t=g) (hg:(g:K)≠0)
    (hs:(s:K)*x=0) (ht:(t:K)*x=0) : x=0 := by
  have H := congrArg (fun z:Int=>(z:K)) h
  push_cast at H
  have E : (g:K)*x=(u:K)*((s:K)*x)+(v:K)*((t:K)*x) := by rw [←H]; ring
  rw [hs,ht,mul_zero,mul_zero,add_zero] at E
  exact (mul_eq_zero.mp E).resolve_left hg

#print axioms E1_force_zero
#print axioms E2_force_zero
#print axioms E3_force_zero
#print axioms two_scales_force_zero
end D5CertificateImplications
