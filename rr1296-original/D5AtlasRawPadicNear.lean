import D5AtlasRawDecodedNear
namespace D5AtlasRawPadicNear
open D5AtlasRawDecodedNear D5AtlasRawPhaseContinuity D5AtlasRawAxes D5AtlasRawNormReady D5AtlasRawInitialActual
open D5AtlasRawLocalPhase D5AtlasRawPhaseActual D5SixNormBridge D5OuterLocalBridge QuadraticAlgebra Filter
open scoped Topology
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
noncomputable def mRaw (T:Fin 5→KP)(z:Fin 8→KP):KP:=z 6^2+U T*V T*z 7^2
noncomputable def deltaRaw (z:Fin 8→KP):KP:=z 2*z 4-z 5*z 1
theorem mRaw_norm (T:Fin 5→KP)(z:Fin 8→KP):
    QuadraticAlgebra.norm (⟨z 6,z 7⟩:Q (U T*V T))=mRaw T z:=by simp [QuadraticAlgebra.norm_def,mRaw,pow_two,mul_assoc]
theorem finite_valuation_open {X:Type*}[TopologicalSpace X]{n:ℕ}(f:X→Fin n→KP)(x:X)
    (H:ContinuousAt f x)(hn:∀ i,f x i≠0):
    ∀ᶠ y in 𝓝 x,∀ i, f y i≠0∧Padic.valuation (f y i)=Padic.valuation (f x i):=by
  filter_upwards [finite_norms_open f x H hn] with y hy
  intro i
  have E:‖f y i+ -(f x i)‖<‖-(f x i)‖:=by simpa [←sub_eq_add_neg,_root_.norm_neg] using hy i
  have N:‖f y i‖=‖f x i‖:=by simpa [_root_.norm_neg] using Padic.norm_eq_of_norm_add_lt_right E
  have HN:f y i≠0:=by intro E;rw [E,_root_.norm_zero] at N;exact (norm_ne_zero_iff.mpr (hn i)) N.symm
  refine ⟨HN,?_⟩
  rw [Padic.norm_eq_zpow_neg_valuation HN,Padic.norm_eq_zpow_neg_valuation (hn i)] at N
  have hp:(1:ℝ)<p:=by exact_mod_cast (Fact.out:p.Prime).one_lt
  exact neg_inj.mp ((zpow_right_inj₀ (by positivity:(0:ℝ)<p) (ne_of_gt hp)).mp N)
theorem integral_open {X:Type*}[TopologicalSpace X]{n:ℕ}(f:X→Fin n→KP)(x:X)
    (H:ContinuousAt f x)(hn:∀ i,f x i∈PadicInt.subring p):
    ∀ᶠ y in 𝓝 x,∀ i,f y i∈PadicInt.subring p:=by
  have J(i:Fin n):ContinuousAt (fun y=>‖f y i-f x i‖) x:=
    ((continuous_apply i).continuousAt.comp H |>.sub continuousAt_const).norm
  have HH(i:Fin n):∀ᶠ y in 𝓝 x,‖f y i-f x i‖<1:=by
    apply (J i).eventually_lt continuousAt_const
    simp
  filter_upwards [Filter.eventually_all.mpr HH] with y hy i
  change ‖f y i‖≤1
  have E:‖f y i‖≤max ‖f y i-f x i‖ ‖f x i‖:=by
    simpa [sub_add_cancel] using Padic.nonarchimedean (f y i-f x i) (f x i)
  exact E.trans (max_le (le_of_lt (hy i)) (hn i))
/-- Actual eight p-adic integer coefficients continue on an open
neighborhood on the cubic variety, preserving both m,Delta valuations
and every integral coordinate. No bound on p is needed. -/
theorem padic_phase_near (T:Fin 5→KP)(hC:cube T=0)(hc:(-4/3:KP)*V T≠0)
    (hz:(Z T)^3-dRaw T≠0)(z:Fin 8→ZP)(H:Phase8 T z):
    ∃ out:(Fin 5→KP)→Fin 8→KP,
      Tendsto out (𝓝 T) (𝓝 (fun i=>(z i:KP)))∧
      ∀ᶠ Q in 𝓝 T,cube Q=0→∃ z':Fin 8→ZP,
        (∀ i,(z' i:KP)=out Q i)∧Phase8 Q z'∧
        Padic.valuation (mRaw Q (out Q))=Padic.valuation (mRaw T (fun i=>(z i:KP)))∧
        Padic.valuation (deltaRaw (out Q))=Padic.valuation (deltaRaw (fun i=>(z i:KP))):=by
  let z0:Fin 8→KP:=fun i=>(z i:KP)
  have hm:mRaw T z0≠0:=by rw [←mRaw_norm];exact H.2.1
  have hd:deltaRaw z0≠0:=H.2.2.1
  obtain ⟨out,ht,hE⟩:=near_decoded T hC hc hz z0 H.2.1 (phase8_to_eqs T z H)
  have hT:out T=z0:=eq_of_tendsto_nhds ht
  have hCont:ContinuousAt out T:=by unfold ContinuousAt;rw [hT];exact ht
  have hInt:=integral_open out T hCont (by rw [hT];intro i;exact (z i).property)
  let f: (Fin 5→KP)→Fin 2→KP:=fun Q=>![mRaw Q (out Q),deltaRaw (out Q)]
  have HC:ContinuousAt f T:=by
    apply continuousAt_pi.2
    intro i
    have hi(j:Fin 8):ContinuousAt (fun Q=>out Q j) T:=(continuous_apply j).continuousAt.comp hCont
    have hU:ContinuousAt (U (R:=KP)) T:=by unfold U;fun_prop
    have hV:ContinuousAt (V (R:=KP)) T:=by unfold V;fun_prop
    fin_cases i
    · exact (hi 6).pow 2 |>.add ((hU.mul hV).mul ((hi 7).pow 2))
    · exact ((hi 2).mul (hi 4)).sub ((hi 5).mul (hi 1))
  have hf:∀ i,f T i≠0:=by intro i;fin_cases i <;> simp [f,hT,hm,hd]
  refine ⟨out,ht,?_⟩
  filter_upwards [hE,hInt,finite_valuation_open f T HC hf] with Q HQ hI hV
  intro hCQ
  let z':Fin 8→ZP:=fun i=>⟨out Q i,hI i⟩
  have E:∀ i,(z' i:KP)=out Q i:=fun _=>rfl
  have HM:mRaw Q (out Q)≠0:=(hV 0).1
  have HD:deltaRaw (out Q)≠0:=(hV 1).1
  have HL:IsUnit (⟨out Q 6,out Q 7⟩:D5SixNormBridge.Q (U Q*V Q)):=invQ_unit _ _ (by rw [mRaw_norm];exact HM)
  have Hphase:Phase8 Q z':=by
    unfold Phase8
    dsimp only [z']
    exact ⟨HL,by change QuadraticAlgebra.norm (⟨out Q 6,out Q 7⟩:D5SixNormBridge.Q (U Q*V Q))≠0;rw [mRaw_norm];exact HM,HD,(HQ hCQ).1,(HQ hCQ).2⟩
  refine ⟨z',E,Hphase,?_,?_⟩
  · simpa [f,hT] using (hV 0).2
  · simpa [f,hT] using (hV 1).2
#print axioms mRaw_norm
#print axioms finite_valuation_open
#print axioms integral_open
#print axioms padic_phase_near
end D5AtlasRawPadicNear


