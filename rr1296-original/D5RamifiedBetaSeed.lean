import D5CompFieldMap
namespace D5RamifiedBetaSeed
open Polynomial QuadraticAlgebra D5ResidueCubic D5NormCoeffExact D5NormDivisibility D5CubicAdjActual
open D5SixNormBridge D5OuterLocalBridge D5ActualPadicNorm D5CubicFieldEmbedding D5FactorUnitBridge D5CubicLinearSplit
open D5RamifiedCompanion D5CompFieldMap D5ActualOneRemaining D5PadicSplitNonunitFull
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- Entire actual nonnegative-z ramified square test at p≥5:
    only nonzero residual factors must supply squares; the possible
    one remaining linear factor is determined by the same total norm.
    No separate local reciprocity premise. -/
theorem ramified_beta_seed (d A C0 Z:ZP)(h k:KP)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)(hc:PadicInt.toZMod C0≠0)
    (hz:(Z:KP)^3-(d:KP)≠0)(hH:h^2+(A:KP)*k^2=(C0:KP)*((Z:KP)^3-(d:KP)))
    (ht:∀ f:Polynomial (ZMod p),Irreducible f→f.Monic→f∣cub (PadicInt.toZMod d)→
        IsUnit (AdjoinRoot.mk f (C (PadicInt.toZMod C0)*(C (PadicInt.toZMod Z)-X)))→
        ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f (C (PadicInt.toZMod C0)*(C (PadicInt.toZMod Z)-X))):
    ∃ w:Six (d:KP) (A:KP),w*star w=beta (d:KP) (A:KP) (C0:KP) (Z:KP):=by
  let bar:ZP→+*ZMod p:=PadicInt.toZMod
  by_cases hZ:(bar Z)^3=bar d
  · obtain ⟨α,hα,hαZ,_,_⟩:=padic_bad_root d Z hd h3 hZ
    have hα0:bar α≠0:=by
      intro H
      have E:=congrArg bar hα
      rw [map_pow,H,zero_pow (by decide:3≠0)] at E
      exact hd E.symm
    have hαbar:(bar α)^3=bar d:=by rw [←map_pow,hα]
    have Ht:∀ f:Polynomial (ZMod p),Irreducible f→f.Monic→f∣cub ((bar α)^3)→
        IsUnit (AdjoinRoot.mk f (C (bar C0)*(C (bar Z)-X)))→
        ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f (C (bar C0)*(C (bar Z)-X)):=by rw [hαbar];exact ht
    obtain ⟨a,ha,ha'⟩:=companion_square α C0 Z hα0 h2 h3 hc hαZ.symm Ht
    let F:=compFieldMap α
    have H:=congrArg F ha'
    rw [map_pow,compFieldMap_mk] at H
    simp only [Polynomial.map_mul,Polynomial.map_sub,map_C,map_X] at H
    have Hc:∃ a b:AdjoinRoot (compQ (α:KP)),a^2+AdjoinRoot.of _ (A:KP)*b^2=
      AdjoinRoot.mk _ (C (C0:KP)*(C (Z:KP)-X)):=by
      refine ⟨F a,0,?_⟩
      rw [zero_pow (by decide: (2:ℕ)≠0),mul_zero,add_zero]
      exact H
    have hα':(α:KP)^3=(d:KP):=by
      have E:=congrArg (PadicInt.Coe.ringHom (p:=p)) hα
      rw [map_pow] at E
      exact E
    have hαnz:(α:KP)≠0:=by
      intro E
      have EE:α=0:=not_ne_iff.mp (fun hn=>PadicInt.coe_ne_zero.mpr hn E)
      exact hα0 (by rw [EE,map_zero])
    have hcnz:(C0:KP)≠0:=by
      intro E
      have EE:C0=0:=not_ne_iff.mp (fun hn=>PadicInt.coe_ne_zero.mpr hn E)
      exact hc (by rw [EE,map_zero])
    exact actual_companion_recovers_beta _ _ _ _ _ _ _ hα' hαnz (by norm_num) hcnz hz hH Hc
  · let B:=C C0*(C Z-X)
    let B0:=C (bar C0)*(C (bar Z)-X)
    have H0:IsUnit (AdjoinRoot.mk (cub (bar d)) B0):=by
      simp only [B0,map_mul,map_sub,AdjoinRoot.mk_C]
      apply IsUnit.mul
      · exact (isUnit_iff_ne_zero.mpr hc).map (AdjoinRoot.of _)
      · have HN:N (bar d) (bar Z) (-1) 0=(bar Z)^3-bar d:=by unfold N;ring
        have HH:=quad_unit (bar d) (bar Z) (-1) 0 (by rw [HN];exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hZ))
        have HE:quad (bar Z) (-1) 0=C (bar Z)-X:=by simp [quad,map_neg];ring
        rw [HE] at HH
        exact HH
    have Htest:∀ f:Polynomial (ZMod p),Irreducible f→f.Monic→f∣cub (bar d)→
      ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f (B.map bar):=by
      intro f hf hfm hfd
      have Hmap:B.map bar=B0:=by simp [B,B0]
      rw [Hmap]
      exact ht f hf hfm hfd (factor_unit _ _ _ hfd H0)
    obtain ⟨a,ha,ha'⟩:=cubic_factor_square_to_padic d B h2 h3 hd Htest
    let F:=cubicFieldMap d
    let a0:AdjoinRoot (cubicP d):=a
    have Ea:a0^2=AdjoinRoot.mk (cubicP d) (C C0*(C Z-X)):=ha'
    have HH:(F a0)^2=F (AdjoinRoot.mk (cubicP d) (C C0*(C Z-X))):=by
      rw [←map_pow F,Ea]
    rw [map_mul (AdjoinRoot.mk (cubicP d)),map_sub (AdjoinRoot.mk (cubicP d)),AdjoinRoot.mk_C,AdjoinRoot.mk_C] at HH
    rw [show AdjoinRoot.mk (cubicP d) X=AdjoinRoot.root (cubicP d) from rfl,map_mul,map_sub,cubicFieldMap_of,cubicFieldMap_of,cubicFieldMap_root] at HH
    refine ⟨⟨F a0,0⟩,?_⟩
    ext
    · simpa [beta,re_mul,re_star,im_star,pow_two] using HH
    · simp [beta,im_mul,im_star,re_star]
#print axioms ramified_beta_seed
end D5RamifiedBetaSeed

