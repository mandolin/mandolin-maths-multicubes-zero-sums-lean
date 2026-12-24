import D5SmallPrimeCubic
import Mathlib.NumberTheory.Padics.Hensel
namespace D5SmallPrimeSplit
open Polynomial D5SmallPrimeCubic D5PadicGeneralUnitAll

/-- p=3 actual fivetest dichotomy: either Q3 cubic field or quadratic split. -/
theorem padic3_split_or_cubic [Fact (Nat.Prime 3)] (r d:ℤ_[3])
    (hd:4*d+r^3+1=0):
    Irreducible (X^3-C (d:ℚ_[3])) ∨ ∃ j:ℤ_[3],j^2= -r:=by
  by_cases H:(PadicInt.toZModPow 2 r)^3= -1
  · right
    have Hcast:=mod9_r_cube_neg (PadicInt.toZModPow 2 r) H
    have H1:PadicInt.toZMod r= -1:=by
      have HH:=PadicInt.cast_toZModPow (p:=3) 1 2 (by decide) r
      have HE:(PadicInt.toZModPow (p:=3) 1:ℤ_[3]→+*ZMod 3)=PadicInt.toZMod:=by
        apply ZMod.ringHom_eq_of_ker_eq
        rw [PadicInt.ker_toZModPow,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,pow_one]
      have H' : (PadicInt.toZModPow (p:=3) 1) r= -1:=HH.symm.trans Hcast
      rwa [HE] at H'
    have hr0:PadicInt.toZMod r≠0:=by rw [H1];exact neg_ne_zero.mpr one_ne_zero
    have Hj:(1:ZMod 3)^2= -PadicInt.toZMod (r*1):=by rw [mul_one,H1,neg_neg,one_pow]
    obtain ⟨j,hj,_⟩:=padic_split_from_residue r 1 (by change ¬((2:ℕ):ZMod 3)=0;rw [ZMod.natCast_eq_zero_iff];decide) hr0 (by simp) 1 Hj
    exact ⟨j,by simpa only [mul_one] using hj⟩
  · exact Or.inl (padic3_cubic_no_root r d H hd)

/-- Actual Q2 square root for −r when r≡−1 mod8. Uses the strong
    p-adic Hensel theorem at 1, derivative norm 1/2, residual ≤1/8,
    rather than a nonexistent unit derivative at p=2. -/
theorem padic2_split_mod8 [Fact (Nat.Prime 2)] (r:ℤ_[2])
    (h:PadicInt.toZModPow 3 r= -1):
    ∃ j:ℤ_[2],j^2= -r:=by
  have Hmem:r+1∈(Ideal.span {(2:ℤ_[2])^3}:Ideal ℤ_[2]):=by
    change r+1∈(Ideal.span {((2:ℕ):ℤ_[2])^3}:Ideal ℤ_[2])
    rw [←PadicInt.ker_toZModPow (p:=2) 3,RingHom.mem_ker,map_add,map_one,h,neg_add_cancel]
  have Hn:‖r+1‖≤(2:ℝ)^(-3:ℤ):=(PadicInt.norm_le_pow_iff_mem_span_pow (p:=2) (r+1) 3).2 Hmem
  let f:Polynomial ℤ_[2]:=X^2+C r
  have hF:f.aeval (1:ℤ_[2])=r+1:=by simp [f];ring
  have hD:f.derivative.aeval (1:ℤ_[2])=2:=by simp [f,derivative_pow]
  have H2:‖(2:ℤ_[2])‖=(2:ℝ)⁻¹:=by
    exact PadicInt.norm_p (p:=2)
  have Hstrong:‖f.aeval (1:ℤ_[2])‖<‖f.derivative.aeval (1:ℤ_[2])‖^2:=by
    rw [hF,hD,H2]
    norm_num at Hn ⊢
    linarith
  obtain ⟨j,hj,_,_,_⟩:=hensels_lemma Hstrong
  refine ⟨j,?_⟩
  simp only [f,aeval_add,aeval_X_pow,aeval_C] at hj
  exact eq_neg_of_add_eq_zero_left hj

#print axioms padic3_split_or_cubic
#print axioms padic2_split_mod8
end D5SmallPrimeSplit
