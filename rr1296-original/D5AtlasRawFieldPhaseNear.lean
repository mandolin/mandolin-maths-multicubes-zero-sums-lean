import D5AtlasRawPhaseMaps
namespace D5AtlasRawFieldPhaseNear
set_option maxHeartbeats 400000
open D5AtlasRawCubicRatio D5AtlasRawAxes D5AtlasRawNormReady D5AtlasRawInitialActual
open D5AtlasRawPhaseActual D5AtlasRawPhaseMaps D5AtlasRawPhaseContinuity D5AtlasRawPhaseIFT D5AtlasRawTargetIFT
open D5ActualGuard D5SixNormBridge D5SixNormLaws D5OuterLocalBridge QuadraticAlgebra Filter
open scoped Topology
variable {K:Type*}[NontriviallyNormedField K][CompleteSpace K][CharZero K]
/-- Physical local phase equations in six unnormalized field
coefficients and the two lambda coefficients. -/
def eqs (T:Fin 5→K)(w:V6 K)(l:Fin 2→K):Prop:=
  let d:=dRaw T
  let A:=U T*V T
  let L:Q A:=⟨l 0,l 1⟩
  mkSix d A w*star (mkSix d A w)=(scalar d A L*star (scalar d A L))*beta d A ((-4/3)*V T) (Z T)∧
    sixNorm d A (mkSix d A w)=(L*star L)*L*Hraw T
theorem point_phase (T:Fin 5→K)(hC:cube T=0)(hc:(-4/3:K)*V T≠0)
    (hz:(Z T)^3-dRaw T≠0)(s:V6 K)(l:Fin 2→K)
    (H:mkSix (dRaw T) (U T*V T) s*star (mkSix (dRaw T) (U T*V T) s)=
      beta (dRaw T) (U T*V T) ((-4/3)*V T) (Z T)):
    let lo:=phaseCoords (phaseInput T s l)
    eqs T (scMap (U T*V T,lo,s)) lo:=by
  let a:=U T*V T
  let n:=sixNorm (dRaw T) a (mkSix (dRaw T) a s)
  let Lq:Q a:=adjusted a n (Hraw T) ⟨l 0,l 1⟩
  have hn:QuadraticAlgebra.norm n≠0:=by
    rw [actual_norm_beta _ _ _ _ _ H]
    exact mul_ne_zero (pow_ne_zero _ hc) hz
  have hp:=adjusted_phase a n (Hraw T) (⟨l 0,l 1⟩:Q a) hn (norm_Hraw_same T hC s H)
  change n*Lq=Hraw T*star Lq at hp
  have EL:phaseCoords (phaseInput T s l)=qcoords Lq:=actual_phaseMap T s l
  dsimp only
  rw [EL]
  have HL:(⟨qcoords Lq 0,qcoords Lq 1⟩:Q a)=Lq:=by ext <;> rfl
  unfold eqs scMap
  dsimp only
  rw [HL]
  exact rescale_phase (dRaw T) a ((-4/3)*V T) (Z T) (Hraw T) Lq s H hp

/-- Starting at any actual physical phase, not an arbitrary new
base center, the same phase can be continued locally on the cubic
zero set; all eight field coefficients approach the ORIGINAL values. -/
theorem near_phase (T:Fin 5→K)(hC:cube T=0)(hc:(-4/3:K)*V T≠0)
    (hz:(Z T)^3-dRaw T≠0)(w:V6 K)(l:Fin 2→K)
    (hL:QuadraticAlgebra.norm (⟨l 0,l 1⟩:Q (U T*V T))≠0)(HE:eqs T w l):
    ∃ W:(Fin 5→K)→V6 K,∃ L:(Fin 5→K)→Fin 2→K,
      Tendsto W (𝓝 T) (𝓝 w)∧Tendsto L (𝓝 T) (𝓝 l)∧
      ∀ᶠ Q in 𝓝 T,cube Q=0→eqs Q (W Q) (L Q):=by
  let d:=dRaw T
  let A:=U T*V T
  let L0:Q A:=⟨l 0,l 1⟩
  let s0:=scalarCoords A (invQ A L0) w
  have H:=unscale d A ((-4/3)*V T) (Z T) (Hraw T) w L0 hL HE.1 HE.2
  obtain ⟨hW0,hB0,hP0⟩:=H
  change scalarCoords A L0 s0=w at hW0
  change mkSix d A s0*star (mkSix d A s0)=beta d A ((-4/3)*V T) (Z T) at hB0
  change sixNorm d A (mkSix d A s0)*L0=Hraw T*star L0 at hP0
  obtain ⟨s,hS,hGood⟩:=target_near T (by norm_num) hc hz s0 hB0
  have hsT:s T=s0:=eq_of_tendsto_nhds hS
  let N0:=sixNorm d A (mkSix d A s0)
  have hN0:QuadraticAlgebra.norm N0≠0:=by
    rw [actual_norm_beta _ _ _ _ _ hB0]
    exact mul_ne_zero (pow_ne_zero _ hc) hz
  let f:(Fin 5→K)→Fin 7→K:=fun Q=>phaseInput Q (s Q) l
  have HF:Tendsto f (𝓝 T) (𝓝 (phaseInput T s0 l)):=
    (phaseInput_cont l).continuousAt.tendsto.comp (tendsto_id.prodMk_nhds hS)
  have HD:(phaseInput T s0 l 1)^2+(phaseInput T s0 l 0)*(phaseInput T s0 l 2)^2≠0:=by
    change N0.re^2+A*N0.im^2≠0
    simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using hN0
  let L:=phaseCoords ∘ f
  have HL:Tendsto L (𝓝 T) (𝓝 l):=by
    have B:phaseCoords (phaseInput T s0 l)=l:=by
      rw [actual_phaseMap]
      change qcoords (adjusted A N0 (Hraw T) L0)=l
      rw [adjusted_base A N0 _ _ hN0 (by norm_num) hP0]
      funext i;fin_cases i <;> rfl
    rw [←B]
    exact (phase_continuousAt _ HD).tendsto.comp HF
  let W:(Fin 5→K)→V6 K:=fun Q=>scMap (U Q*V Q,L Q,s Q)
  have HW:Tendsto W (𝓝 T) (𝓝 w):=by
    have HUA:ContinuousAt (fun Q:Fin 5→K=>U Q*V Q) T:=by unfold U V;fun_prop
    have E:Tendsto (fun Q=>(U Q*V Q,L Q,s Q)) (𝓝 T) (𝓝 (A,l,s0)):=
      HUA.tendsto.prodMk_nhds (HL.prodMk_nhds hS)
    have B:scMap (A,l,s0)=w:=hW0
    rw [←B]
    exact scMap_cont.continuousAt.tendsto.comp E
  refine ⟨W,L,HW,HL,?_⟩
  have HC:Continuous (fun Q:Fin 5→K=>(-4/3:K)*V Q):=by unfold V;fun_prop
  have HZ:Continuous (fun Q:Fin 5→K=>(Z Q)^3-dRaw Q):=by unfold Z dRaw U V;fun_prop
  have Hc:∀ᶠ Q in 𝓝 T,(-4/3:K)*V Q≠0:=HC.continuousAt.eventually_ne hc
  have Hz:∀ᶠ Q in 𝓝 T,(Z Q)^3-dRaw Q≠0:=HZ.continuousAt.eventually_ne hz
  filter_upwards [hGood,Hc,Hz] with Q HQ hcQ hzQ
  intro hCq
  exact point_phase Q hCq hcQ hzQ (s Q) l HQ
#print axioms point_phase
#print axioms near_phase
end D5AtlasRawFieldPhaseNear






