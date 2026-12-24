import D5AtlasRawBetaIFT
import D5AtlasRawNormReady
namespace D5AtlasRawTargetIFT
open D5AtlasRawBetaIFT D5AtlasRawCubicRatio D5AtlasRawAxes D5AtlasRawNormReady
open D5OuterLocalBridge D5ActualGuard D5SixNormBridge Filter
open scoped Topology
variable {K:Type*}[NontriviallyNormedField K][CompleteSpace K]
def sourceParams (T:Fin 5→K):Param4 K:=
  ![dRaw T,U T*V T,(-4/3)*V T,Z T]
theorem sourceParams_cont :Continuous (sourceParams (K:=K)):=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [sourceParams,dRaw,U,V,Z] <;> fun_prop
theorem target_near (T:Fin 5→K)(h2:(2:K)≠0)(hc:(-4/3:K)*V T≠0)
    (hz:(Z T)^3-dRaw T≠0)(w:V6 K)
    (H:mkSix (dRaw T) (U T*V T) w*star (mkSix (dRaw T) (U T*V T) w)=
      beta (dRaw T) (U T*V T) ((-4/3)*V T) (Z T)):
    ∃ W:(Fin 5→K)→V6 K,Tendsto W (𝓝 T) (𝓝 w)∧
    ∀ᶠ Q in 𝓝 T,mkSix (dRaw Q) (U Q*V Q) (W Q)*star (mkSix (dRaw Q) (U Q*V Q) (W Q))=
      beta (dRaw Q) (U Q*V Q) ((-4/3)*V Q) (Z Q):=by
  obtain ⟨g,hg,hG⟩:=beta_near (dRaw T) (U T*V T) ((-4/3)*V T) (Z T) h2 hc hz w H
  have hT:Tendsto sourceParams (𝓝 T) (𝓝 (sourceParams T)):=sourceParams_cont.continuousAt.tendsto
  refine ⟨g∘sourceParams,hg.comp hT,?_⟩
  filter_upwards [hT.eventually hG] with Q HQ
  exact HQ
#print axioms sourceParams_cont
#print axioms target_near
end D5AtlasRawTargetIFT


