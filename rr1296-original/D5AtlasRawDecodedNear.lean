import D5AtlasRawFieldPhaseNear
import D5AtlasRawLocalPhase
namespace D5AtlasRawDecodedNear
open D5AtlasRawCubicRatio D5AtlasRawAxes D5AtlasRawNormReady D5AtlasRawInitialActual D5AtlasRawFieldPhaseNear
open D5ActualGuard D5SixNormBridge D5OuterLocalBridge QuadraticAlgebra Filter
open scoped Topology
variable {K:Type*}[NontriviallyNormedField K][CompleteSpace K][CharZero K]
def physical (T:Fin 5→K)(z:Fin 8→K):V6 K:=![V T*z 0,V T*z 1,V T*z 2,z 3,z 4,z 5]
def lambdaVec (z:Fin 8→K):Fin 2→K:=![z 6,z 7]
def decode (T:Fin 5→K)(w:V6 K)(l:Fin 2→K):Fin 8→K:=![w 0/V T,w 1/V T,w 2/V T,w 3,w 4,w 5,l 0,l 1]
theorem physical_decode (T:Fin 5→K)(hV:V T≠0)(w:V6 K)(l:Fin 2→K):
    physical T (decode T w l)=w:=by
  funext i;fin_cases i <;> simp [physical,decode,hV] <;> field_simp
theorem lambda_decode (T:Fin 5→K)(w:V6 K)(l:Fin 2→K):
    lambdaVec (decode T w l)=l:=by funext i;fin_cases i <;> rfl
theorem decode_physical (T:Fin 5→K)(hV:V T≠0)(z:Fin 8→K):
    decode T (physical T z) (lambdaVec z)=z:=by
  funext i;fin_cases i <;> simp [decode,physical,lambdaVec,hV]
def decodedEqs (T:Fin 5→K)(z:Fin 8→K):Prop:=eqs T (physical T z) (lambdaVec z)
theorem near_decoded (T:Fin 5→K)(hC:cube T=0)(hc:(-4/3:K)*V T≠0)
    (hz:(Z T)^3-dRaw T≠0)(z:Fin 8→K)
    (hL:QuadraticAlgebra.norm (⟨z 6,z 7⟩:Q (U T*V T))≠0)(HE:decodedEqs T z):
    ∃ out:(Fin 5→K)→Fin 8→K,Tendsto out (𝓝 T) (𝓝 z)∧
      ∀ᶠ Q in 𝓝 T,cube Q=0→decodedEqs Q (out Q):=by
  have hV:V T≠0:=(mul_ne_zero_iff.mp hc).2
  obtain ⟨W,L,hW,hLt,hE⟩:=near_phase T hC hc hz (physical T z) (lambdaVec z) hL HE
  let out:=fun Q=>decode Q (W Q) (L Q)
  have hVc:Continuous (V (R:=K)):=by unfold V;fun_prop
  have hVt:Tendsto (V (R:=K)) (𝓝 T) (𝓝 (V T)):=hVc.continuousAt.tendsto
  have hT:Tendsto out (𝓝 T) (𝓝 (decode T (physical T z) (lambdaVec z))) :=by
    apply tendsto_pi_nhds.2
    intro i
    have E(j:Fin 6):Tendsto (fun Q=>W Q j) (𝓝 T) (𝓝 (physical T z j)):=(continuous_apply j).continuousAt.tendsto.comp hW
    have F(j:Fin 2):Tendsto (fun Q=>L Q j) (𝓝 T) (𝓝 (lambdaVec z j)):=(continuous_apply j).continuousAt.tendsto.comp hLt
    fin_cases i
    · exact (E 0).div hVt hV
    · exact (E 1).div hVt hV
    · exact (E 2).div hVt hV
    · exact E 3
    · exact E 4
    · exact E 5
    · exact F 0
    · exact F 1
  rw [decode_physical T hV] at hT
  refine ⟨out,hT,?_⟩
  have hVN:∀ᶠ Q in 𝓝 T,V Q≠0:=hVc.continuousAt.eventually_ne hV
  filter_upwards [hE,hVN] with Q HQ hvQ
  intro hCQ
  unfold decodedEqs
  change eqs Q (physical Q (decode Q (W Q) (L Q))) (lambdaVec (decode Q (W Q) (L Q)))
  rw [physical_decode Q hvQ,lambda_decode]
  exact HQ hCQ
/-- Exact field version of the existing original eight p-adic phase
data; no division by common gcd and no new scale choice. -/
theorem phase8_to_eqs {p:ℕ}[Fact p.Prime](T:Fin 5→ℚ_[p])(z:Fin 8→ℤ_[p])
    (h:D5AtlasRawLocalPhase.Phase8 T z):
    decodedEqs T (fun i=>(z i:ℚ_[p])):=⟨h.2.2.2.1,h.2.2.2.2⟩
#print axioms physical_decode
#print axioms decode_physical
#print axioms near_decoded
#print axioms phase8_to_eqs
end D5AtlasRawDecodedNear

