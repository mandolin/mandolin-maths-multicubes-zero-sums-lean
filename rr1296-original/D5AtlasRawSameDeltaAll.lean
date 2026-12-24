import D5AtlasRawSameDeltaPadic
namespace D5AtlasRawSameDeltaAll
open D5AtlasRawSameDeltaSeven D5AtlasRawSameDeltaNorm
open D5AtlasRawPrecisionDecode D5AtlasRawPhaseNumerators D5AtlasRawGuardJoint D5AtlasRawClearBinding D5AtlasRawPhysicalGuardScales
open D5AtlasRawIntegralPolys D5AtlasRawGuardFamily D5AtlasRawSevenCoprime D5AtlasRawFiveCoprime D5AtlasRawJointSeven
open D5PhaseReplay D5ActualGuard D5SixNormLaws D5PhasePolynomial D5SixNormBridge D5OuterPrecisionRecover D5PhaseVectorReplay D5NormalizedPhase QuadraticAlgebra
/-- The actual raw seven-modulus guard choice, all original coordinate
precision, and both original phase norm equalities are attained by
one common delta, not a subsequent separate norm witness. -/
theorem same_delta_all (d A V:ℤ)(hd:d≠0)(hA:A≠0)(hV:V≠0)
    (w0:Tri (A:ℚ))(eta0:Q (A:ℚ))(he:QuadraticAlgebra.norm eta0≠0)
    (hw:QuadraticAlgebra.norm (triNorm (d:ℚ) (A:ℚ) w0)≠0)
    (H0:Q (A:ℚ))(heta:IsUnit eta0)(hphase:triNorm (d:ℚ) (A:ℚ) w0*star eta0=H0*eta0)
    (R L:ℕ)(hR:0<R)(hL:L≠0)
    (S0 S3:Finset ℕ)(hS:∀ p∈S3,p.Prime)
    (hSbad:∀ p,p.Prime→p∣(bad d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)).natAbs→p∈S3)
    (hSup:∀ p,p.Prime→p∣commonDen A V w0 eta0 R*L→p∈S3)
    (hLp:∀ p∈S3,p∉S0→p∣L)
    (a:Fin 6→ℤ)(za:Fin 8→ℤ)
    (hz:∀ i,(za i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 a) i)
    (hm:origM A za≠0)(hD:origDelta za≠0)
    (hOld:∀ p,p.Prime→p∉S0→p∈S3→¬p∣(origDelta za).natAbs∧¬p∣(origM A za).natAbs)
    (olds:Fin 5→ℤ)(h5:pairwiseOutside S0 olds)
    (hInc:∀ p:ℕ,p.Prime→p∉S0→(∃ i:Fin 5,p∣(olds i).natAbs)→p∈S3):
    ∃ x:Fin 6→ℤ,∃ z:Fin 8→ℤ,∃ W:Tri (A:ℚ),∃ l:Q (A:ℚ),
      D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x=targetVec (A:ℚ) W l∧
      (∀ i,(z i:ℚ)=decodeQ (V:ℚ) (targetVec (A:ℚ) W l) i)∧
      mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) W)*star (mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) W))=
        (scalar (d:ℚ) (A:ℚ) l*star (scalar (d:ℚ) (A:ℚ) l))*(mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) w0)*star (mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) w0)))∧
      sixNorm (d:ℚ) (A:ℚ) (mkSix (d:ℚ) (A:ℚ) (triCoords (A:ℚ) W))=(l*star l)*l*H0∧
      (∀ i,(z i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x) i)∧
      (∀ i,(z i:ZMod L)=(za i:ZMod L))∧origM A z≠0∧origDelta z≠0∧
      (∀ p:ℕ,p.Prime→p∉S3→D5AtlasRawEndpointCRT.good p
        (family d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)) (fun i=>(x i:ZMod p)))∧
      pairwiseOutside7 S0 (seven olds (origDelta z) (origM A z))∧
      (∀ p:ℕ,p.Prime→p∉S3→p∣(origDelta z).natAbs→¬p∣(z 2).natAbs):=by
  obtain ⟨x,z,hz',hRes,HM,HD,hAll,H7,He⟩:=same_delta_seven d A V hd hA hV w0 eta0 he hw R L hR hL S0 S3 hS hSbad hSup hLp a za hz hm hD hOld olds h5 hInc
  obtain ⟨W,l,H,HZ,HW,HN⟩:=physical_norms d A V hV w0 eta0 H0 heta hphase R hR x z hz' HM
  exact ⟨x,z,W,l,H,HZ,HW,HN,hz',hRes,HM,HD,hAll,H7,He⟩
#print axioms same_delta_all
end D5AtlasRawSameDeltaAll
