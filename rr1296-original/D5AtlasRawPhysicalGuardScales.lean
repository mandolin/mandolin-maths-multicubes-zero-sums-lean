import D5AtlasRawClearBinding
import D5NormalizedPhase
import D5OuterPrecisionRecover
namespace D5AtlasRawPhysicalGuardScales
open D5AtlasRawClearBinding D5AtlasRawIntegralPolys D5AtlasRawGuardJoint
open D5PhasePolynomial D5SixNormBridge D5PhaseVectorReplay D5NormalizedPhase D5OuterPrecisionRecover QuadraticAlgebra
open D5AtlasRawSevenCoprime D5AtlasRawFiveCoprime D5AtlasRawJointSeven
def origM (A:ℤ)(z:Fin 8→ℤ):ℤ:=z 6^2+A*z 7^2
def origDelta (z:Fin 8→ℤ):ℤ:=z 2*z 4-z 5*z 1
/-- Exact integer identities for the cleared list evaluated at
    the SAME delta, assuming original eight coefficients have
    already been integrally decoded. The original target V
    factor occurs exactly in cross and e, not m. -/
theorem decode_scales (d A V:ℤ)(hV:V≠0)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))
    (R:ℕ)(hR:0<R)(x:Fin 6→ℤ)(z:Fin 8→ℤ)
    (hz:∀ i,(z i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x) i):
    let Dη:=etaDen (A:ℚ) eta0
    let Dw:=wDen (A:ℚ) w0
    MvPolynomial.eval x (mP d A (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0))=((Dη:ℤ)*R)^2*origM A z∧
    MvPolynomial.eval x (deltaP d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0))=
      ((Dw:ℤ)*Dη*R)^2*V*origDelta z∧
    MvPolynomial.eval x (eP d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0))=
      (Dw:ℤ)*Dη*R*V*z 2:=by
  let W:=triScale (A:ℚ) (QuadraticAlgebra.C (R:ℚ)⁻¹) (wPoly (d:ℚ) (A:ℚ) w0 eta0 (fun i=>(x i:ℚ)))
  let L:=QuadraticAlgebra.C (R:ℚ)⁻¹*lambdaPoly (d:ℚ) (A:ℚ) eta0 (fun i=>(x i:ℚ))
  have Hv:(V:ℚ)≠0:=by exact_mod_cast hV
  have H:=clear_scales d A w0 eta0 R hR x
  have H0:∀ i,(z i:ℚ)=decodeQ (V:ℚ) (targetVec (A:ℚ) W L) i:=by
    intro i
    rw [←D5NormalizedPhase.globalVec_repr]
    exact hz i
  have h1:(W 1).re=(V:ℚ)*(z 1:ℚ):=by
    have E:=H0 1
    change (z 1:ℚ)=(W 1).re/(V:ℚ) at E
    exact (by simpa [mul_comm] using ((eq_div_iff Hv).mp E).symm)
  have h2:(W 2).re=(V:ℚ)*(z 2:ℚ):=by
    have E:=H0 2
    change (z 2:ℚ)=(W 2).re/(V:ℚ) at E
    exact (by simpa [mul_comm] using ((eq_div_iff Hv).mp E).symm)
  have h4:(W 1).im=(z 4:ℚ):=(H0 4).symm
  have h5:(W 2).im=(z 5:ℚ):=(H0 5).symm
  have h6:L.re=(z 6:ℚ):=(H0 6).symm
  have h7:L.im=(z 7:ℚ):=(H0 7).symm
  change _=_∧_=_∧_=_ at H
  have Hm:QuadraticAlgebra.norm L=(origM A z:ℚ):=by
    rw [QuadraticAlgebra.norm_def,h6,h7]
    simp [origM]
    ring
  have HD:D5AtlasRawDeltaDet.cross (A:ℚ) W=(V:ℚ)*(origDelta z:ℚ):=by
    rw [D5AtlasRawDeltaDet.cross,h1,h2,h4,h5]
    simp [origDelta]
    ring
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have E:=H.1
    change (MvPolynomial.eval x (mP d A (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)):ℚ)=((etaDen (A:ℚ) eta0:ℚ)*R)^2*QuadraticAlgebra.norm L at E
    rw [Hm] at E
    exact_mod_cast E
  · have E:=H.2.1
    change (MvPolynomial.eval x (deltaP d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)):ℚ)=
      ((wDen (A:ℚ) w0:ℚ)*etaDen (A:ℚ) eta0*R)^2*D5AtlasRawDeltaDet.cross (A:ℚ) W at E
    rw [HD] at E
    rw [←mul_assoc] at E
    exact_mod_cast E
  · have E:=H.2.2
    change (MvPolynomial.eval x (eP d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)):ℚ)=
      (wDen (A:ℚ) w0:ℚ)*etaDen (A:ℚ) eta0*R*(W 2).re at E
    rw [h2,←mul_assoc] at E
    exact_mod_cast E
theorem dvd_multiple (p:ℕ)(a b c:ℤ)(H:b=c*a)(h:p∣a.natAbs):p∣b.natAbs:=by
  rw [H,Int.natAbs_mul]
  exact dvd_mul_of_dvd_right h _
/-- Outside original S3, the cleared integer polynomials being
    mutually good implies the actual normalized integer m,Delta,e
    are good: if actual bad divisibilities hold, so do cleared
    bad divisibilities. No assumption that clearing scalars are
    units is needed for this implication. Inside S3 use original
    phase-local units, NOT cleared polynomial units. -/
theorem physical_seven_transfer (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)
    (S0 S3:Finset ℕ)(x:Fin 6→ℤ)(z:Fin 8→ℤ)(old:Fin 5→ℤ)
    (h5:pairwiseOutside S0 old)
    (hInc:∀ p:ℕ,p.Prime→p∉S0→(∃ i:Fin 5,p∣(old i).natAbs)→p∈S3)
    (hOld:∀ p:ℕ,p.Prime→p∉S0→p∈S3→¬p∣(origDelta z).natAbs∧¬p∣(origM A z).natAbs)
    (cm cD ce:ℤ)
    (hm:MvPolynomial.eval x (mP d A er ei)=cm*origM A z)
    (hD:MvPolynomial.eval x (deltaP d A wr wi er ei)=cD*origDelta z)
    (he:MvPolynomial.eval x (eP d A wr wi er ei)=ce*z 2)
    (hAll:∀ p:ℕ,p.Prime→p∉S3→D5AtlasRawEndpointCRT.good p (D5AtlasRawGuardFamily.family d A wr wi er ei) (fun i=>(x i:ZMod p))):
    pairwiseOutside7 S0 (seven old (origDelta z) (origM A z))∧
    (∀ p:ℕ,p.Prime→p∉S3→p∣(origDelta z).natAbs→¬p∣(z 2).natAbs):=by
  refine ⟨seven_extend S0 S3 old _ _ h5 hInc hOld ?_,?_⟩
  · intro p hp hs hp3 E
    obtain ⟨_,H,_⟩:=unpack d A wr wi er ei p (fun i=>(x i:ZMod p)) (hAll p hp hp3)
    rw [D5AtlasRawEndpointCRT.eval_cast,D5AtlasRawEndpointCRT.eval_cast] at H
    rcases H with HM|HD
    · exact ((cast_nonzero_iff _ _).1 HM) (dvd_multiple p _ _ cm hm E.2)
    · exact ((cast_nonzero_iff _ _).1 HD) (dvd_multiple p _ _ cD hD E.1)
  · intro p hp hs H D
    obtain ⟨_,_,H⟩:=unpack d A wr wi er ei p (fun i=>(x i:ZMod p)) (hAll p hp hs)
    rw [D5AtlasRawEndpointCRT.eval_cast,D5AtlasRawEndpointCRT.eval_cast] at H
    rcases H with HE|HD
    · exact ((cast_nonzero_iff _ _).1 HE) (dvd_multiple p _ _ ce he D)
    · exact ((cast_nonzero_iff _ _).1 HD) (dvd_multiple p _ _ cD hD ‹p∣(origDelta z).natAbs›)
#print axioms decode_scales
#print axioms dvd_multiple
#print axioms physical_seven_transfer
end D5AtlasRawPhysicalGuardScales

