import D5AtlasRawNormIFT
import D5AtlasRawNormVBinding
namespace D5AtlasRawBetaIFT
open D5AtlasRawCubicRatio D5AtlasRawNormIFT D5AtlasRawNormVBinding
open D5SixNormBridge D5ActualGuard D5OuterLocalBridge Filter
open scoped Topology
variable {K:Type*}[NontriviallyNormedField K][CompleteSpace K]
abbrev Param4 (K:Type*):=Fin 4→K
def bparam (x:Param4 K):Par K:=(x 0,x 1,![x 2*x 3,-x 2,0])
theorem bparam_cont :Continuous (bparam (K:=K)):=by
  unfold bparam
  apply (continuous_apply 0).prodMk
  apply (continuous_apply 1).prodMk
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop
/-- Local continuous actual wstar on varying d,A,C0,Z; the original
quadratic norm equation is solved in the changing six-dimensional
étale algebra itself. No global Hasse principle, local norm index, or
uniform S0 valuation bound is assumed here. -/
theorem beta_near (d A C0 Z:K)(h2:(2:K)≠0)(hc:C0≠0)(hz:Z^3-d≠0)
    (w:V6 K)(H:mkSix d A w*star (mkSix d A w)=beta d A C0 Z):
    ∃ W:Param4 K→V6 K,
      Tendsto W (𝓝 (![d,A,C0,Z]:Param4 K)) (𝓝 w)∧
      ∀ᶠ x in 𝓝 (![d,A,C0,Z]:Param4 K),
        mkSix (x 0) (x 1) (W x)*star (mkSix (x 0) (x 1) (W x))=beta (x 0) (x 1) (x 2) (x 3):=by
  have HV: normV d A w=![C0*Z,-C0,0]:=(beta_equiv d A C0 Z w).mp H
  have hd:detV d (normV d A w)≠0:=by rw [HV,det_beta];exact mul_ne_zero (pow_ne_zero _ hc) hz
  obtain ⟨g,hg,hGood⟩:=norm_near d A w h2 hd
  have B:bparam (![d,A,C0,Z]:Param4 K)=(d,A,normV d A w):=by simp [bparam,HV]
  have hB:Tendsto bparam (𝓝 (![d,A,C0,Z]:Param4 K)) (𝓝 (d,A,normV d A w)):=by
    rw [←B]
    exact bparam_cont.continuousAt.tendsto
  refine ⟨g∘bparam,hg.comp hB,?_⟩
  filter_upwards [hB.eventually hGood] with x Hx
  apply (beta_equiv (x 0) (x 1) (x 2) (x 3) ((g∘bparam) x)).mpr
  exact Hx
/-- Explicit specialization covers every ordinary prime, including 2
as a place of the characteristic-zero field Q_2. -/
theorem padic_beta_near (p:ℕ)[Fact p.Prime](d A C0 Z:ℚ_[p])(hc:C0≠0)(hz:Z^3-d≠0)
    (w:V6 ℚ_[p])(H:mkSix d A w*star (mkSix d A w)=beta d A C0 Z):
    ∃ W:Param4 ℚ_[p]→V6 ℚ_[p],
      Tendsto W (𝓝 (![d,A,C0,Z]:Param4 ℚ_[p])) (𝓝 w)∧
      ∀ᶠ x in 𝓝 (![d,A,C0,Z]:Param4 ℚ_[p]),
        mkSix (x 0) (x 1) (W x)*star (mkSix (x 0) (x 1) (W x))=beta (x 0) (x 1) (x 2) (x 3):=
  beta_near d A C0 Z (by norm_num) hc hz w H
#print axioms bparam_cont
#print axioms beta_near
#print axioms padic_beta_near
end D5AtlasRawBetaIFT

