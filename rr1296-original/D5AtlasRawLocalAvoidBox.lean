import D5ActualPadicAvoid
import D5AtlasRawNormReady
namespace D5AtlasRawLocalAvoidBox
open MvPolynomial D5ActualPadicAvoid D5ActualAdicPrecision
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
/-- Nonzero multivariate polynomial in same-target local coordinates
    can be avoided inside any prescribed p^n box, with actual local
    INTEGER coordinates. No geometric center is used as an input. -/
theorem in_padic_box {k:ℕ}(F:MvPolynomial (Fin k) KP)(hF:F≠0)(a:Fin k→ZP)(n:ℕ):
    ∃ b:Fin k→ZP,
      (∀ i,PadicInt.toZModPow n (b i)=PadicInt.toZModPow n (a i))∧
      MvPolynomial.eval (fun i=>(b i:KP)) F≠0:=by
  let M:ℕ:=p^n
  have hp:p≠0:=(Fact.out:p.Prime).ne_zero
  have hM:M≠0:=pow_ne_zero _ hp
  let f:Fin k→ℤ→KP:=fun i z=>(a i:KP)+(M:KP)*(z:KP)
  have hFj:∀ i,Function.Injective (f i):=by
    intro i x y H
    change (a i:KP)+(M:KP)*(x:KP)=(a i:KP)+(M:KP)*(y:KP) at H
    have E:(M:KP)*((x:KP)-(y:KP))=0:=by linear_combination H
    have hM':(M:KP)≠0:=by exact_mod_cast hM
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hM')
  obtain ⟨z,hz⟩:=integer_grid_nonzero k F hF f hFj
  let b:Fin k→ZP:=fun i=>a i+(M:ZP)*(z i:ZP)
  have HM:PadicInt.toZModPow n (M:ZP)=0:=by
    rw [map_natCast]
    exact ZMod.natCast_self _
  refine ⟨b,?_,?_⟩
  · intro i
    simp only [b,map_add,map_mul,HM,zero_mul,add_zero]
  · simpa only [b,PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_intCast,f] using hz

theorem residue_mono (n m:ℕ)(h:n≤m)(x y:ZP)
    (H:PadicInt.toZModPow m x=PadicInt.toZModPow m y):
    PadicInt.toZModPow n x=PadicInt.toZModPow n y:=by
  have E:=congrArg (ZMod.cast : ZMod (p^m)→ZMod (p^n)) H
  simpa only [PadicInt.cast_toZModPow n m h] using E

/-- Any nonzero actual p-adic integer has its norm (hence valuation)
    constant in a sufficiently deep exact residue box. -/
theorem scalar_norm_box (x:ZP)(hx:x≠0):
    ∃ n:ℕ,∀ y:ZP,PadicInt.toZModPow n y=PadicInt.toZModPow n x→‖y‖=‖x‖:=by
  obtain ⟨n,hn⟩:=PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hx)
  refine ⟨n,?_⟩
  intro y H
  have hd:=residue_dist_le n y x H
  rw [dist_eq_norm] at hd
  have E:‖y+(-x)‖<‖-x‖:=by simpa only [←sub_eq_add_neg,norm_neg] using hd.trans_lt hn
  simpa only [norm_neg] using PadicInt.norm_eq_of_norm_add_lt_right E
#print axioms in_padic_box
#print axioms residue_mono
#print axioms scalar_norm_box
end D5AtlasRawLocalAvoidBox


