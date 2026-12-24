import D5Padic2TraceField
namespace D5Padic2K2Integral
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5NormDivisibility D5OuterLocalBridge
open D5Padic2TraceField D5CubicAdjActual D5ActualOneRemaining D5PadicSplitNonunitFull
open D5CubicLinearSplit D5CubicComplement D5CubicCompResidue D5ResidueCubic
variable [Fact (Nat.Prime 2)]
local notation "ZP" => ℤ_[2]
local notation "KP" => ℚ_[2]

/-- The p2 k=2 trace-form branch with integral normalized z and unit
    c0,d: independent original beta norm for unit beta or one bad
    residue root. No local reciprocity premise. -/
theorem k2_integral_seed (d C0 Z:ZP)(q:ZPˣ)(r h k:KP)
    (hq:4*((q:ZP):KP)=r+1)(hd:PadicInt.toZMod d≠0)(hc:PadicInt.toZMod C0≠0)
    (hn:(Z:KP)^3-(d:KP)≠0)(hH:h^2+r*k^2=(C0:KP)*((Z:KP)^3-(d:KP))):
    ∃ w:Six (d:KP) r,w*star w=beta (d:KP) r (C0:KP) (Z:KP):=by
  let bar:ZP→+*ZMod 2:=PadicInt.toZMod
  have h3:(3:ZMod 2)≠0:=by change ¬((3:ℕ):ZMod 2)=0;rw [ZMod.natCast_eq_zero_iff];decide
  by_cases hZ:(bar Z)^3=bar d
  · obtain ⟨α,hα,hαZ,_,_⟩:=padic_bad_root d Z hd h3 hZ
    have hα0:bar α≠0:=by
      intro E
      have H:=congrArg bar hα
      rw [map_pow,E,zero_pow (by decide:3≠0)] at H
      exact hd H.symm
    let F:=compQ α
    let B:=C C0*(C Z-X)
    have hF:F.map bar=compQ (bar α):=by simp only [F,compQ,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,map_pow] <;> rfl
    have Hsep:(F.map bar).Separable:=by rw [hF];exact compQ_separable _ hα0 h3
    have Hbeta:IsUnit (AdjoinRoot.mk (F.map bar) (B.map bar)):=by
      rw [hF]
      simp only [B,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_mul,map_sub,AdjoinRoot.mk_C]
      apply IsUnit.mul
      · exact (isUnit_iff_ne_zero.mpr hc).map (AdjoinRoot.of _)
      · apply complement_linear_unit
        apply isUnit_iff_ne_zero.mpr
        change (bar Z)^2+bar α*bar Z+(bar α)^2≠0
        rw [←hαZ]
        have E:(bar α)^2+bar α*bar α+(bar α)^2=3*(bar α)^2:=by ring
        rw [E]
        exact mul_ne_zero h3 (pow_ne_zero _ hα0)
    have H:=trace_to_original F B q r hq (compQ_monic α) Hsep Hbeta
    have hFM:F.map PadicInt.Coe.ringHom=compQ (α:KP):=by simp only [F,compQ,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,map_pow] <;> rfl <;> rfl
    rw [hFM] at H
    simp only [B,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X] at H
    have Hcomp:∃ a b:AdjoinRoot (compQ (α:KP)),a^2+AdjoinRoot.of _ r*b^2=
      AdjoinRoot.mk _ (C (C0:KP)*(C (Z:KP)-X)):=H
    have ha':(α:KP)^3=(d:KP):=by
      have E:=congrArg (PadicInt.Coe.ringHom (p:=2)) hα
      rw [map_pow] at E;exact E
    have hαnz:(α:KP)≠0:=by
      intro E
      have EE:α=0:=not_ne_iff.mp (fun h=>PadicInt.coe_ne_zero.mpr h E)
      exact hα0 (by rw [EE,map_zero])
    have hcnz:(C0:KP)≠0:=by
      intro E
      have EE:C0=0:=not_ne_iff.mp (fun h=>PadicInt.coe_ne_zero.mpr h E)
      exact hc (by rw [EE,map_zero])
    exact actual_companion_recovers_beta _ _ _ _ _ _ _ ha' hαnz (by norm_num) hcnz hn hH Hcomp
  · let F:=cubicP d
    let B:=C C0*(C Z-X)
    have hF:F.map bar=cub (bar d):=by simp [F,cubicP,cub]
    have Hsep:(F.map bar).Separable:=by rw [hF];exact cub_separable _ hd h3
    have Hbeta:IsUnit (AdjoinRoot.mk (F.map bar) (B.map bar)):=by
      rw [hF]
      simp only [B,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_mul,map_sub,AdjoinRoot.mk_C]
      apply IsUnit.mul
      · exact (isUnit_iff_ne_zero.mpr hc).map (AdjoinRoot.of _)
      · have HN:N (bar d) (bar Z) (-1) 0=(bar Z)^3-bar d:=by unfold N;ring
        have H:=quad_unit (bar d) (bar Z) (-1) 0 (by rw [HN];exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hZ))
        have E:quad (bar Z) (-1) 0=C (bar Z)-X:=by simp only [quad,map_neg,map_one,map_zero,zero_mul,add_zero];ring
        rw [E] at H
        exact H
    have H:=trace_to_original F B q r hq (monic_X_pow_sub_C _ (by decide)) Hsep Hbeta
    have hFM:F.map PadicInt.Coe.ringHom=cubicP (d:KP):=by simp [F,cubicP] <;> rfl
    rw [hFM] at H
    simp only [B,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X] at H
    obtain ⟨a,b,hab⟩:=H
    refine ⟨⟨a,b⟩,?_⟩
    ext
    · simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg]
      rw [←pow_two,mul_assoc,←pow_two,hab]
      simp only [map_mul,map_sub,AdjoinRoot.mk_C]
      rfl
    · simp [beta] <;> ring

#print axioms k2_integral_seed
end D5Padic2K2Integral

