import D5AtlasRawGuardDirection
namespace D5AtlasRawGuardJoint
open D5AtlasRawIntegralPolys D5AtlasRawGuardFamily D5AtlasRawGuardDirection
open D5AtlasRawMinorDirection D5AtlasRawEndpointCRT D5AtlasRawJointDeltaLine
open D5PhasePolynomial D5SixNormBridge QuadraticAlgebra
theorem unpack (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)(p:ℕ)(z:Fin 6→ZMod p)
    (H:good p (family d A wr wi er ei) z):
    (∃ i j:Fin 6,MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) z (D5AtlasRawIntegralPolys.minorP d A i j)≠0)∧
    (MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) z (mP d A er ei)≠0∨
      MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) z (deltaP d A wr wi er ei)≠0)∧
    (MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) z (eP d A wr wi er ei)≠0∨
      MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) z (deltaP d A wr wi er ei)≠0):=by
  obtain ⟨i,h⟩:=H 0
  refine ⟨⟨(idx i).1,(idx i).2,?_⟩,?_,?_⟩
  · simpa [family] using h
  · obtain ⟨i,h⟩:=H 1
    by_cases h0:i=0
    · subst i
      exact Or.inl (by simpa [family] using h)
    · by_cases h1:i=1
      · subst i
        exact Or.inr (by simpa [family] using h)
      · exact False.elim (h (by simp [family,h0,h1]))
  · obtain ⟨i,h⟩:=H 2
    by_cases h0:i=0
    · subst i
      exact Or.inl (by simpa [family] using h)
    · by_cases h1:i=1
      · subst i
        exact Or.inr (by simpa [family] using h)
      · exact False.elim (h (by simp [family,h0,h1]))
/-- ACTUAL three bad-zero-set exclusions on a single integer delta,
    with no separate choice per list, prime, or direction.
    Input S includes prime factors of the explicit polynomial bad
    (small/non-etale/fixed-norm primes). Actual S3 includes previous
    moduli, already prescribed by the outer branch; all their
    supplied prime-power boxes survive. -/
theorem joint_integer_delta (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)
    (S:Finset ℕ)(hS:∀ p∈S,p.Prime)(n:ℕ→ℕ)(hn:∀ p∈S,1≤n p)
    (Hbad:bad d A wr wi er ei≠0)
    (hSbad:∀ p:ℕ,p.Prime→p∣(bad d A wr wi er ei).natAbs→p∈S)
    (a:Fin 6→ℤ)
    (hm:MvPolynomial.eval a (mP d A er ei)≠0)
    (hD:MvPolynomial.eval a (deltaP d A wr wi er ei)≠0):
    ∃ x:Fin 6→ℤ,
      MvPolynomial.eval x (mP d A er ei)≠0∧
      MvPolynomial.eval x (deltaP d A wr wi er ei)≠0∧
      (∀ p∈S,∀ i,(x i:ZMod (p^n p))=(a i:ZMod (p^n p)))∧
      ∀ p:ℕ,p.Prime→p∉S→good p (family d A wr wi er ei) (fun i=>(x i:ZMod p)):=by
  obtain ⟨i,j,hM⟩:=base_good d A wr wi er ei a Hbad hm hD
  have HA:∀ l:Fin 3,∃ i:Fin 36,MvPolynomial.eval a (family d A wr wi er ei l i)≠0:=by
    intro l
    fin_cases l
    · exact ⟨idx.symm (i,j),by change MvPolynomial.eval a (family d A wr wi er ei 0 (idx.symm (i,j)))≠0;simpa [family] using hM⟩
    · exact ⟨0,by change MvPolynomial.eval a (family d A wr wi er ei 1 0)≠0;simpa [family] using hm⟩
    · exact ⟨1,by change MvPolynomial.eval a (family d A wr wi er ei 2 1)≠0;simpa [family] using hD⟩
  have HF(p:ℕ)(hp:p.Prime)(hs:p∉S):∃ z:Fin 6→ZMod p,good p (family d A wr wi er ei) z:=by
    exact finite_data d A wr wi er ei p hp (fun E=>hs (hSbad p hp E))
  obtain ⟨D,hD0,HD⟩:=joint_direction d A wr wi er ei a Hbad hm hD
  let G:=mP d A er ei*deltaP d A wr wi er ei
  have HG:MvPolynomial.eval a G≠0:=by dsimp only [G];rw [map_mul];exact mul_ne_zero hm hD
  obtain ⟨x,hx,hCRT,hAll⟩:=joint_delta_actual_guard S hS n hn a (family d A wr wi er ei) HA HF D hD0 HD G HG
  dsimp only [G] at hx
  rw [map_mul] at hx
  exact ⟨x,(mul_ne_zero_iff.mp hx).1,(mul_ne_zero_iff.mp hx).2,hCRT,hAll⟩
#print axioms unpack
#print axioms joint_integer_delta
end D5AtlasRawGuardJoint


