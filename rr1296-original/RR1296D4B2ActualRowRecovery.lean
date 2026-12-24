import RR1296D4B2ActualPrincipalModN
namespace RR1296D4B2ActualRowRecovery
open Polynomial RR1296D4B2ActualIdealIndex RR1296D4B2ActualPrimeIdealProduct RR1296D4B2ActualPrincipalModN
open scoped BigOperators
variable (f : ℤ[X])
theorem additive_row_factors_source_eval (n : ℕ) (hn : 0<n) (t : ℤ) (h : (n:ℤ)∣f.eval t)
    (theta : AdjoinRoot f→+ZMod n) (hkill : ∀ a∈sourceIdeal f n t,theta a=0) (x : AdjoinRoot f) :
    theta x=theta 1*actualSourceEval f n t h x := by
  letI : NeZero n := ⟨hn.ne'⟩
  let e := actualSourceEval f n t h
  let k := (e x).val
  have H : x-(k:AdjoinRoot f)∈sourceIdeal f n t := by
    rw [←source_eval_kernel f n t h]
    change e (x-(k:AdjoinRoot f))=0
    rw [map_sub,map_natCast]
    simp [k]
  have E := hkill _ H
  rw [map_sub,sub_eq_zero] at E
  calc theta x=theta (k:AdjoinRoot f) := E
    _=k • theta 1 := by rw [←nsmul_one,map_nsmul]
    _=theta 1*e x := by rw [nsmul_eq_mul]; simp [k,mul_comm]
theorem row_kills_source_ideal_of_principal (n q : ℕ) (t : ℤ) (s : Fin 9→ℤ) (hc : IsCoprime (n:ℤ) (q:ℤ))
    (a : AdjoinRoot f) (hp : sourceIdeal f n t*∏ i : Fin 9,sourceIdeal f q (s i)=Ideal.span ({a}:Set (AdjoinRoot f)))
    (theta : AdjoinRoot f→+ZMod n) (hkill : ∀ b,theta (a*b)=0) : ∀ x∈sourceIdeal f n t,theta x=0 := by
  intro x hx
  rw [←actual_principal_sum_mod_n f n q t s hc a hp] at hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [map_add,hkill,zero_add]
  have E : AdjoinRoot.of f (n:ℤ)*c=n • c := by simp [nsmul_eq_mul]
  rw [E,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
theorem exact_source_projective_row_recovery (n : ℕ) (hn : 0<n) (t y : ℤ) (h : (n:ℤ)∣f.eval t) (g : ℤ[X])
    (hg : ((g.eval t:ℤ):ZMod n)=(y:ZMod n))
    (theta : AdjoinRoot f→+ZMod n) (hkill : ∀ a∈sourceIdeal f n t,theta a=0) :
    theta (1+18*AdjoinRoot.root f)=theta 1*(1+18*(t:ZMod n)) ∧
      3*theta 1*theta (AdjoinRoot.mk f g)=3*(theta 1)^2*(y:ZMod n) := by
  constructor
  · rw [additive_row_factors_source_eval f n hn t h theta hkill]
    simp [source_eval_root,map_ofNat]
  · rw [additive_row_factors_source_eval f n hn t h theta hkill (AdjoinRoot.mk f g),source_eval_mk,hg]
    ring
#print axioms additive_row_factors_source_eval
#print axioms row_kills_source_ideal_of_principal
#print axioms exact_source_projective_row_recovery
end RR1296D4B2ActualRowRecovery

