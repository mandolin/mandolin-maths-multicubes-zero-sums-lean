import D5AtlasRawGuardFamily
namespace D5AtlasRawGuardDirection
open D5AtlasRawIntegralPolys D5AtlasRawGuardFamily D5AtlasRawMinorDirection
open D5AtlasRawPairDirection D5AtlasRawEDeltaDirection D5AtlasRawGenericDirection
open D5AtlasRawFiniteMinorGood D5PhasePolynomial D5SixNormBridge QuadraticAlgebra
variable {K:Type}[Field K]
theorem map_minorQ (d A:ℤ)(i j:Fin 6):
    MvPolynomial.map (Int.castRingHom ℚ) (D5AtlasRawIntegralPolys.minorP d A i j)=
      D5AtlasRawMinorDirection.minorP (d:ℚ) (A:ℚ) i j:=by
  change (MvPolynomial.map (Int.castRingHom ℚ))
      (((D5AtlasRawMulMat.mulMat (MvPolynomial.C d) (MvPolynomial.C A) MvPolynomial.X).submatrix i.succAbove j.succAbove).det)=_
  rw [RingHom.map_det]
  change (((D5AtlasRawMulMat.mulMat (MvPolynomial.C d) (MvPolynomial.C A) MvPolynomial.X).submatrix i.succAbove j.succAbove).map (MvPolynomial.map (Int.castRingHom ℚ))).det=_
  rw [←Matrix.submatrix_map,D5AtlasRawMulMat.mulMat_map]
  simp [D5AtlasRawMinorDirection.minorP]
theorem evalQ_cast (p:PZ ℤ)(a:Fin 6→ℤ):
    MvPolynomial.eval (fun i=>(a i:ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) p)=(MvPolynomial.eval a p:ℚ):=by
  rw [←MvPolynomial.eval₂_eq_eval_map]
  exact (MvPolynomial.eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a p).symm
theorem evalInt_fromQ {K:Type}[Field K][CharZero K](p:PZ ℤ)(x:Fin 6→K):
    MvPolynomial.eval₂ (Int.castRingHom K) x p=
      MvPolynomial.eval₂ (algebraMap ℚ K) x (MvPolynomial.map (Int.castRingHom ℚ) p):=by
  rw [MvPolynomial.eval₂_map]
  have E:(algebraMap ℚ K).comp (Int.castRingHom ℚ)=Int.castRingHom K:=by ext a;simp
  rw [E]
/-- One explicit basepoint with actual nonzero m and Delta
    suffices for ALL three char-zero lists at that same point. -/
theorem base_good (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)(a:Fin 6→ℤ)
    (Hbad:bad d A wr wi er ei≠0)
    (hm:MvPolynomial.eval a (mP d A er ei)≠0)
    (hD:MvPolynomial.eval a (deltaP d A wr wi er ei)≠0):
    ∃ (i j:Fin 6),MvPolynomial.eval a (D5AtlasRawIntegralPolys.minorP d A i j)≠0:=by
  let φ:ℤ→+*ℚ:=Int.castRingHom ℚ
  have H:φ (bad d A wr wi er ei)≠0:=fun E=>Hbad (Int.cast_injective (α:=ℚ) (by simpa [φ] using E))
  rw [bad_eval] at H
  have HA:φ A≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).1).2
  have Hd:φ d≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).1).1).2
  let aq:Fin 6→ℚ:=fun i=>φ (a i)
  have Hm:QuadraticAlgebra.norm (lambdaPoly (φ d) (φ A) (eta φ A er ei) aq)≠0:=by
    intro E
    apply hm
    apply Int.cast_injective (α:=ℚ)
    change φ (MvPolynomial.eval a (mP d A er ei))=φ 0
    have H:φ (MvPolynomial.eval a (mP d A er ei))=MvPolynomial.eval₂ φ aq (mP d A er ei):=
      MvPolynomial.eval₂_comp_left φ (RingHom.id ℤ) a (mP d A er ei)
    rw [H,eval_m,E,map_zero]
  obtain ⟨i,j,Hij⟩:=exists_minor _ (det_from_norm (φ d) (φ A) Hd HA (by norm_num) (by norm_num) (w φ A wr wi) (eta φ A er ei) aq Hm)
  refine ⟨i,j,?_⟩
  intro E
  apply Hij
  rw [←eval_minor]
  have H:φ (MvPolynomial.eval a (D5AtlasRawIntegralPolys.minorP d A i j))=MvPolynomial.eval₂ φ aq (D5AtlasRawIntegralPolys.minorP d A i j):=MvPolynomial.eval₂_comp_left φ (RingHom.id ℤ) a (D5AtlasRawIntegralPolys.minorP d A i j)
  rw [E,map_zero] at H
  exact H.symm
/-- A product of the three already-proved nonzero actual direction
    polynomials, over Q, supplies one common direction criterion
    for every integer-list polynomial. -/
theorem joint_direction (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)(a:Fin 6→ℤ)
    (Hbad:bad d A wr wi er ei≠0)
    (hm:MvPolynomial.eval a (mP d A er ei)≠0)
    (hD:MvPolynomial.eval a (deltaP d A wr wi er ei)≠0):
    ∃ D:R,D≠0∧∀ h:Fin 6→ℤ,MvPolynomial.eval (fun i=>(h i:ℚ)) D≠0→
      ∀ t:AlgebraicClosure ℚ,∀ l:Fin 3,∃ i:Fin 36,
        MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ))
          (fun z=>(a z:AlgebraicClosure ℚ)+t*(h z:AlgebraicClosure ℚ)) (family d A wr wi er ei l i)≠0:=by
  let φ:ℤ→+*ℚ:=Int.castRingHom ℚ
  have H:φ (bad d A wr wi er ei)≠0:=fun E=>Hbad (Int.cast_injective (α:=ℚ) (by simpa [φ] using E))
  rw [bad_eval] at H
  have HW:QuadraticAlgebra.norm (triNorm (φ d) (φ A) (w φ A wr wi))≠0:=(mul_ne_zero_iff.mp H).2
  have HE:QuadraticAlgebra.norm (eta φ A er ei)≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).2
  have HA:φ A≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).1).2
  have Hd:φ d≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).1).1).2
  let aq:Fin 6→ℚ:=fun i=>φ (a i)
  obtain ⟨i,j,hM⟩:=base_good d A wr wi er ei a Hbad hm hD
  have hmQ:MvPolynomial.eval aq (D5AtlasRawDegree.mP (φ d) (φ A) (eta φ A er ei))≠0:=by
    rw [←map_m]
    change MvPolynomial.eval (fun i=>(a i:ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) (mP d A er ei))≠0
    rw [evalQ_cast]
    exact_mod_cast hm
  have hdQ:MvPolynomial.eval aq (D5AtlasRawDeltaLineEval.deltaP (φ d) (φ A) (w φ A wr wi) (eta φ A er ei))≠0:=by
    rw [←D5AtlasRawIntegralPolys.map_delta]
    change MvPolynomial.eval (fun i=>(a i:ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) (deltaP d A wr wi er ei))≠0
    rw [evalQ_cast]
    exact_mod_cast hD
  have hMQ:∃ i j:Fin 6,MvPolynomial.eval aq (D5AtlasRawMinorDirection.minorP (φ d) (φ A) i j)≠0:=by
    refine ⟨i,j,?_⟩
    change MvPolynomial.eval (fun i=>(a i:ℚ)) (D5AtlasRawMinorDirection.minorP (d:ℚ) (A:ℚ) i j)≠0
    rw [←map_minorQ,evalQ_cast]
    exact_mod_cast hM
  obtain ⟨D0,hD0,H0⟩:=physical_minor_direction (φ d) (φ A) Hd HA aq hMQ
  obtain ⟨D1,hD1,H1⟩:=physical_pair_direction (φ d) (φ A) (w φ A wr wi) (eta φ A er ei) Hd HA HE HW aq (Or.inl hmQ)
  obtain ⟨D2,hD2,H2⟩:=physical_e_delta_direction (φ d) (φ A) (w φ A wr wi) (eta φ A er ei) Hd HA HE HW aq (Or.inr hdQ)
  refine ⟨D0*D1*D2,mul_ne_zero (mul_ne_zero hD0 hD1) hD2,?_⟩
  intro h hh t l
  simp only [map_mul,mul_ne_zero_iff] at hh
  let hq:Fin 6→ℚ:=fun i=>(h i:ℚ)
  fin_cases l
  · obtain ⟨i,j,H⟩:=H0 hq hh.1.1 t
    refine ⟨idx.symm (i,j),?_⟩
    change MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) _ (family d A wr wi er ei 0 (idx.symm (i,j)))≠0
    simp [family]
    rw [evalInt_fromQ,map_minorQ]
    simpa [aq,hq,φ] using H
  · rcases H1 hq hh.1.2 t with H|H
    · refine ⟨0,?_⟩
      change MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) _ (family d A wr wi er ei 1 0)≠0
      simp [family]
      rw [evalInt_fromQ,map_m]
      simpa [aq,hq,φ] using H
    · refine ⟨1,?_⟩
      change MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) _ (family d A wr wi er ei 1 1)≠0
      simp [family]
      rw [evalInt_fromQ,D5AtlasRawIntegralPolys.map_delta]
      simpa [aq,hq,φ] using H
  · rcases H2 hq hh.2 t with H|H
    · refine ⟨0,?_⟩
      change MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) _ (family d A wr wi er ei 2 0)≠0
      simp [family]
      rw [evalInt_fromQ,map_e]
      simpa [aq,hq,φ] using H
    · refine ⟨1,?_⟩
      change MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) _ (family d A wr wi er ei 2 1)≠0
      simp [family]
      rw [evalInt_fromQ,D5AtlasRawIntegralPolys.map_delta]
      simpa [aq,hq,φ] using H
#print axioms map_minorQ
#print axioms evalQ_cast
#print axioms evalInt_fromQ
#print axioms base_good
#print axioms joint_direction
end D5AtlasRawGuardDirection


