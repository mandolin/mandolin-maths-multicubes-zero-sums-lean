import D5AtlasRawPhaseNumerators
namespace D5AtlasRawPrecisionDecode
open D5AtlasRawPhaseNumerators D5AtlasRawCompositePrecision D5AtlasRawClearBinding
open D5PhasePolynomial D5SixNormBridge D5OuterPrecisionRecover
/-- Replace a fixed original integer delta with another point in
    the actual denominator-expanded composite lattice. The same
    original normalization R,V,wstar,eta is kept; all eight
    original decoded coordinates remain ordinary integers and
    preserve the chosen composite precision. -/
theorem fixed_decode_preserve (d A V:ℤ)(hV:V≠0)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))
    (R L:ℕ)(hR:0<R)(x a:Fin 6→ℤ)(za:Fin 8→ℤ)
    (hz:∀ i,(za i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 a) i)
    (hCRT:∀ i,(x i:ZMod (commonDen A V w0 eta0 R*L))=(a i:ZMod (commonDen A V w0 eta0 R*L))):
    ∃ z:Fin 8→ℤ,(∀ i,(z i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x) i)∧
      ∀ i,(z i:ZMod L)=(za i:ZMod L):=by
  let D:=commonDen A V w0 eta0 R
  have hD:0<D:=commonDen_pos A V hV w0 eta0 R hR
  have hDa:∀ i,MvPolynomial.eval a (numerators d A V w0 eta0 i)=(D:ℤ)*za i:=by
    intro i
    have E:=numerator_identity d A V hV w0 eta0 R hR a i
    rw [←hz i] at E
    exact_mod_cast E
  obtain ⟨z,hz',hRes⟩:=all_quotients D L (Nat.ne_of_gt hD) x a hCRT (numerators d A V w0 eta0) za hDa
  refine ⟨z,?_,hRes⟩
  intro i
  have E:=numerator_identity d A V hV w0 eta0 R hR x i
  rw [hz' i] at E
  have hD0:(D:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hD)
  apply mul_left_cancel₀ hD0
  simp only [Int.cast_mul,Int.cast_natCast] at E
  exact E
/-- The actual denominator expansion can be supplied by the
    finite S3 prime-power lattice of joint_integer_delta. -/
theorem prime_decode_preserve (d A V:ℤ)(hV:V≠0)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))
    (R L:ℕ)(hR:0<R)(hL:L≠0)(S:Finset ℕ)(n:ℕ→ℕ)(x a:Fin 6→ℤ)(za:Fin 8→ℤ)
    (hz:∀ i,(za i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 a) i)
    (hSup:∀ p,p.Prime→p∣commonDen A V w0 eta0 R*L→p∈S)
    (hn:∀ p∈S,(commonDen A V w0 eta0 R*L).factorization p≤n p)
    (hCRT:∀ p∈S,∀ i,(x i:ZMod (p^n p))=(a i:ZMod (p^n p))):
    ∃ z:Fin 8→ℤ,(∀ i,(z i:ℚ)=decodeQ (V:ℚ) (D5PhaseSync.globalVec (d:ℚ) (A:ℚ) (R:ℚ) w0 eta0 x) i)∧
      ∀ i,(z i:ZMod L)=(za i:ZMod L):=by
  apply fixed_decode_preserve d A V hV w0 eta0 R L hR x a za hz
  intro i
  exact congruence_composite _ (mul_ne_zero (Nat.ne_of_gt (commonDen_pos A V hV w0 eta0 R hR)) hL) S n hSup hn (x i) (a i) (fun p hp=>hCRT p hp i)
#print axioms fixed_decode_preserve
#print axioms prime_decode_preserve
end D5AtlasRawPrecisionDecode


