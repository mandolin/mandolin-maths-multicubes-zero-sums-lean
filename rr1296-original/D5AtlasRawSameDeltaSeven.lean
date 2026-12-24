import D5AtlasRawPrecisionDecode
namespace D5AtlasRawSameDeltaSeven
open D5AtlasRawPrecisionDecode D5AtlasRawPhaseNumerators D5AtlasRawGuardJoint D5AtlasRawClearBinding D5AtlasRawPhysicalGuardScales
open D5AtlasRawIntegralPolys D5AtlasRawGuardFamily D5AtlasRawSevenCoprime D5AtlasRawFiveCoprime D5AtlasRawJointSeven
open D5PhasePolynomial D5SixNormBridge D5OuterPrecisionRecover QuadraticAlgebra
theorem reduce_modulus (p L:ℕ)(hp:p∣L)(a b:ℤ)(H:(a:ZMod L)=(b:ZMod L)):
    (a:ZMod p)=(b:ZMod p):=by
  have E:((L:ℕ):ℤ)∣b-a:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 H
  have HP:(p:ℤ)∣(L:ℤ):=by exact_mod_cast hp
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_trans HP E)
theorem orig_guard_congr (A:ℤ)(p L:ℕ)(hp:p∣L)(a b:Fin 8→ℤ)(H:∀ i,(a i:ZMod L)=(b i:ZMod L)):
    ((origM A a:ℤ):ZMod p)=((origM A b:ℤ):ZMod p)∧
    ((origDelta a:ℤ):ZMod p)=((origDelta b:ℤ):ZMod p):=by
  have E:∀ i,(a i:ZMod p)=(b i:ZMod p):=fun i=>reduce_modulus p L hp _ _ (H i)
  constructor <;> simp [origM,origDelta, E]
/-- Actual original-scale phase and seven moduli, from ONE supplied
basepoint with original (not cleared) local units. All desired local
precision is retained. No independently chosen delta per norm or guard. -/
theorem same_delta_seven (d A V:ℤ)(hd:d≠0)(hA:A≠0)(hV:V≠0)
    (w0:Tri (A:ℚ))(eta0:Q (A:ℚ))(he:QuadraticAlgebra.norm eta0≠0)
    (hw:QuadraticAlgebra.norm (triNorm (d:ℚ) (A:ℚ) w0)≠0)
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
    ∃ x:Fin 6→ℤ,∃ z:Fin 8→ℤ,
      (∀ i,(z i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x) i)∧
      (∀ i,(z i:ZMod L)=(za i:ZMod L))∧origM A z≠0∧origDelta z≠0∧
      (∀ p:ℕ,p.Prime→p∉S3→D5AtlasRawEndpointCRT.good p
        (family d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)) (fun i=>(x i:ZMod p)))∧
      pairwiseOutside7 S0 (seven olds (origDelta z) (origM A z))∧
      (∀ p:ℕ,p.Prime→p∉S3→p∣(origDelta z).natAbs→¬p∣(z 2).natAbs):=by
  let wr:=wrZ (A:ℚ) w0
  let wi:=wiZ (A:ℚ) w0
  let er:=erZ (A:ℚ) eta0
  let ei:=eiZ (A:ℚ) eta0
  let Dη:=etaDen (A:ℚ) eta0
  let Dw:=wDen (A:ℚ) w0
  let n:=fun p=>max 1 ((commonDen A V w0 eta0 R*L).factorization p)
  have Hbad:=bad_cleared_nonzero d A w0 eta0 hd hA he hw
  have Ha:=decode_scales d A V hV w0 eta0 R hR a za hz
  change MvPolynomial.eval a (mP d A er ei)=((Dη:ℤ)*R)^2*origM A za ∧
    MvPolynomial.eval a (deltaP d A wr wi er ei)=((Dw:ℤ)*Dη*R)^2*V*origDelta za ∧ _ at Ha
  have hRz:(R:ℤ)≠0:=by exact_mod_cast (Nat.ne_of_gt hR)
  have hwd:(Dw:ℤ)≠0:=by exact_mod_cast (Nat.ne_of_gt (D5AtlasRawClearCoeffs.denPos (D5AtlasRawMulMat.coords (A:ℚ) w0)))
  have hed:(Dη:ℤ)≠0:=by exact_mod_cast (Nat.ne_of_gt (D5AtlasRawClearCoeffs.denPos (![eta0.re,eta0.im]:Fin 2→ℚ)))
  have Hm:MvPolynomial.eval a (mP d A er ei)≠0:=by
    rw [Ha.1];exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hed hRz)) hm
  have HD:MvPolynomial.eval a (deltaP d A wr wi er ei)≠0:=by
    rw [Ha.2.1];exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hwd hed) hRz)) hV) hD
  obtain ⟨x,hxm,hxD,hCRT,hAll⟩:=joint_integer_delta d A wr wi er ei S3 hS n (fun p _=>le_max_left _ _) Hbad hSbad a Hm HD
  obtain ⟨z,hz',hRes⟩:=prime_decode_preserve d A V hV w0 eta0 R L hR hL S3 n x a za hz hSup (fun p _=>le_max_right _ _) hCRT
  have Hx:=decode_scales d A V hV w0 eta0 R hR x z hz'
  change MvPolynomial.eval x (mP d A er ei)=((Dη:ℤ)*R)^2*origM A z ∧
    MvPolynomial.eval x (deltaP d A wr wi er ei)=((Dw:ℤ)*Dη*R)^2*V*origDelta z ∧
    MvPolynomial.eval x (eP d A wr wi er ei)=(Dw:ℤ)*Dη*R*V*z 2 at Hx
  have HM:origM A z≠0:=by intro E;apply hxm;rw [Hx.1,E,mul_zero]
  have HD':origDelta z≠0:=by intro E;apply hxD;rw [Hx.2.1,E,mul_zero]
  have HOld:∀ p,p.Prime→p∉S0→p∈S3→¬p∣(origDelta z).natAbs∧¬p∣(origM A z).natAbs:=by
    intro p hp hs h3
    have E:=orig_guard_congr A p L (hLp p h3 hs) z za hRes
    have H:=hOld p hp hs h3
    constructor
    · apply (cast_nonzero_iff _ _).1;rw [E.2];exact (cast_nonzero_iff _ _).2 H.1
    · apply (cast_nonzero_iff _ _).1;rw [E.1];exact (cast_nonzero_iff _ _).2 H.2
  obtain ⟨H7,He⟩:=physical_seven_transfer d A wr wi er ei S0 S3 x z olds h5 hInc HOld
    _ _ _ Hx.1 Hx.2.1 Hx.2.2 hAll
  exact ⟨x,z,hz',hRes,HM,HD',hAll,H7,He⟩
#print axioms reduce_modulus
#print axioms orig_guard_congr
#print axioms same_delta_seven
end D5AtlasRawSameDeltaSeven


