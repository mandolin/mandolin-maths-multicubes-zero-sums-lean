import D5AtlasRawCompositePrecision
namespace D5AtlasRawPhaseNumerators
open D5AtlasRawClearBinding D5AtlasRawIntegralPolys D5AtlasRawClearCoeffs D5AtlasRawScalePhase
open D5PhasePolynomial D5SixNormBridge D5PhaseVectorReplay D5NormalizedPhase D5OuterPrecisionRecover QuadraticAlgebra
noncomputable section
def pVec (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ):Fin 8→PZ ℤ:=
  ![(wP d A wr wi er ei 0).re,(wP d A wr wi er ei 1).re,(wP d A wr wi er ei 2).re,
    (wP d A wr wi er ei 0).im,(wP d A wr wi er ei 1).im,(wP d A wr wi er ei 2).im,
    (lP d A er ei).re,(lP d A er ei).im]
theorem eval_pVec (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)(x:Fin 6→ℤ):
    (fun i=>(MvPolynomial.eval x (pVec d A wr wi er ei i):ℚ))=
      targetVec (A:ℚ) (wPoly (d:ℚ) (A:ℚ) (w (Int.castRingHom ℚ) A wr wi) (eta (Int.castRingHom ℚ) A er ei) (fun i=>(x i:ℚ)))
      (lambdaPoly (d:ℚ) (A:ℚ) (eta (Int.castRingHom ℚ) A er ei) (fun i=>(x i:ℚ))) :=by
  let φ:ℤ→+*ℚ:=Int.castRingHom ℚ
  let xq:Fin 6→ℚ:=fun i=>(x i:ℚ)
  let W:=wPoly (φ d) (φ A) (w φ A wr wi) (eta φ A er ei) xq
  let L:=lambdaPoly (φ d) (φ A) (eta φ A er ei) xq
  have Hr(i:Fin 3):(MvPolynomial.eval x (wP d A wr wi er ei i).re:ℚ)=(W i).re:=by
    rw [eval_clear,MvPolynomial.eval₂_eq_eval_map]
    change (D5AtlasRawDegreeEval.ev (φ A) xq (pm φ A (wP d A wr wi er ei i))).re=_
    rw [congrFun (pm_wp φ d A wr wi er ei) i]
    exact congrArg (fun q:D5SixNormBridge.Q (φ A)=>q.re) (congrFun (D5AtlasRawDegreeEval.ev_wp (φ d) (φ A) (w φ A wr wi) (eta φ A er ei) xq) i)
  have Hi(i:Fin 3):(MvPolynomial.eval x (wP d A wr wi er ei i).im:ℚ)=(W i).im:=by
    rw [eval_clear,MvPolynomial.eval₂_eq_eval_map]
    change (D5AtlasRawDegreeEval.ev (φ A) xq (pm φ A (wP d A wr wi er ei i))).im=_
    rw [congrFun (pm_wp φ d A wr wi er ei) i]
    exact congrArg (fun q:D5SixNormBridge.Q (φ A)=>q.im) (congrFun (D5AtlasRawDegreeEval.ev_wp (φ d) (φ A) (w φ A wr wi) (eta φ A er ei) xq) i)
  have Hlr:(MvPolynomial.eval x (lP d A er ei).re:ℚ)=L.re:=by
    rw [eval_clear,MvPolynomial.eval₂_eq_eval_map]
    change (D5AtlasRawDegreeEval.ev (φ A) xq (pm φ A (lP d A er ei))).re=_
    rw [pm_lp,D5AtlasRawDegreeEval.ev_lp]
  have Hli:(MvPolynomial.eval x (lP d A er ei).im:ℚ)=L.im:=by
    rw [eval_clear,MvPolynomial.eval₂_eq_eval_map]
    change (D5AtlasRawDegreeEval.ev (φ A) xq (pm φ A (lP d A er ei))).im=_
    rw [pm_lp,D5AtlasRawDegreeEval.ev_lp]
  funext i
  fin_cases i
  · exact Hr 0
  · exact Hr 1
  · exact Hr 2
  · exact Hi 0
  · exact Hi 1
  · exact Hi 2
  · exact Hlr
  · exact Hli
/-- Actual common positive denominator of the eight polynomial
    coordinates after target V and fixed R normalization. Squaring
    V avoids sign branching, introducing no additional primes. -/
def commonDen (A V:ℤ)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))(R:ℕ):ℕ:=
  wDen (A:ℚ) w0*etaDen (A:ℚ) eta0*R*V.natAbs^2
def numerators (d A V:ℤ)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ)):Fin 8→PZ ℤ:=
  fun i=>MvPolynomial.C (if i.val<3 then V else if i.val<6 then V^2 else (wDen (A:ℚ) w0:ℤ)*V^2)*
    pVec d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0) i
theorem commonDen_pos (A V:ℤ)(hV:V≠0)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))(R:ℕ)(hR:0<R):
    0<commonDen A V w0 eta0 R:=by
  unfold commonDen
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (denPos _) (denPos _)) hR) (pow_pos (Int.natAbs_pos.mpr hV) _)
/-- The eight actual numerator polynomials evaluate exactly to
    commonDen * the original rational decoded phase. -/
theorem numerator_identity (d A V:ℤ)(hV:V≠0)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))(R:ℕ)(hR:0<R)(x:Fin 6→ℤ)(i:Fin 8):
    (MvPolynomial.eval x (numerators d A V w0 eta0 i):ℚ)=
      (commonDen A V w0 eta0 R:ℚ)*decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x) i:=by
  let aw:ℚ:=wDen (A:ℚ) w0
  let ae:ℚ:=etaDen (A:ℚ) eta0
  let W:=wPoly (d:ℚ) (A:ℚ) w0 eta0 (fun i=>(x i:ℚ))
  let L:=lambdaPoly (d:ℚ) (A:ℚ) eta0 (fun i=>(x i:ℚ))
  have hV0:(V:ℚ)≠0:=by exact_mod_cast hV
  have hR0:(R:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hR)
  have HV:((V.natAbs:ℕ):ℚ)^2=(V:ℚ)^2:=by
    have E:=congrArg (fun z:ℤ=>(z:ℚ)) (Int.natAbs_sq V)
    simpa only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using E
  have H:=congrFun (eval_pVec d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0) x) i
  rw [clear_w,clear_eta,w_scale,lambda_scale] at H
  change (MvPolynomial.eval x (pVec d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0) i):ℚ)=
    targetVec (A:ℚ) (triScale (A:ℚ) (QuadraticAlgebra.C (aw*ae)) W) (QuadraticAlgebra.C ae*L) i at H
  unfold numerators
  rw [map_mul,MvPolynomial.eval_C,Int.cast_mul,H,globalVec_repr]
  simp only [commonDen,Nat.cast_mul,Nat.cast_pow,HV]
  change _=aw*ae*(R:ℚ)*(V:ℚ)^2*decodeQ (V:ℚ) (targetVec (A:ℚ) (triScale (A:ℚ) (QuadraticAlgebra.C (R:ℚ)⁻¹) W) (QuadraticAlgebra.C (R:ℚ)⁻¹*L)) i
  fin_cases i <;> simp [targetVec,decodeQ,triScale,re_mul,im_mul] <;> field_simp <;> ring
#print axioms eval_pVec
#print axioms commonDen_pos
#print axioms numerator_identity
end
end D5AtlasRawPhaseNumerators


