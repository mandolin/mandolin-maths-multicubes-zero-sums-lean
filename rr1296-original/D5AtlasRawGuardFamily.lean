import D5AtlasRawFiniteMinorGood
import D5AtlasRawMUnit
namespace D5AtlasRawGuardFamily
open D5AtlasRawIntegralPolys D5AtlasRawMinorDirection D5AtlasRawFiniteMinorGood
open D5AtlasRawEndpointCRT D5PhasePolynomial D5SixNormBridge QuadraticAlgebra
noncomputable section
/-- Actual three guard lists over Z, padded with zeros. The
    first contains all 36 five-minors, not a selected minor. -/
def family (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)(l:Fin 3)(i:Fin 36):PZ ℤ:=
  if l=0 then D5AtlasRawIntegralPolys.minorP d A (idx i).1 (idx i).2
  else if l=1 then
    if i=0 then mP d A er ei else if i=1 then deltaP d A wr wi er ei else 0
  else if i=0 then eP d A wr wi er ei else if i=1 then deltaP d A wr wi er ei else 0
/-- Explicit universal excluded-prime product. 210 removes all
    primes <=9; actual non-etale and two fixed norm denominators
    are represented by their scaled integer coefficients.
    Remaining original S3 primes are included separately. -/
def bad (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ):ℤ:=
  210*d*A*(er^2+A*ei^2)*D5ActualGuard.guard d A (wr 0) (wr 1) (wr 2) (wi 0) (wi 1) (wi 2)
theorem bad_eval {K:Type}[Field K](φ:ℤ→+*K)(d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ):
    φ (bad d A wr wi er ei)=
      210*φ d*φ A*QuadraticAlgebra.norm (eta φ A er ei)*
      QuadraticAlgebra.norm (triNorm (φ d) (φ A) (w φ A wr wi)):=by
  simp only [bad,map_mul,map_add,map_pow,map_ofNat,D5ActualGuard.guard_map]
  have Eq:inputTri (φ A) (fun i:Fin 6=>φ (D5AtlasRawBoundaryDim.tuple wr wi i))=w φ A wr wi:=by
    funext i;fin_cases i <;> rfl
  have H:=D5AtlasRawMUnit.guard_norm (φ d) (φ A) (fun i:Fin 6=>φ (D5AtlasRawBoundaryDim.tuple wr wi i))
  rw [Eq] at H
  change D5ActualGuard.guard (φ d) (φ A) (φ (wr 0)) (φ (wr 1)) (φ (wr 2)) (φ (wi 0)) (φ (wi 1)) (φ (wi 2))=_ at H
  have Heta:QuadraticAlgebra.norm (eta φ A er ei)=φ er^2+φ A*φ ei^2:=by
    rw [QuadraticAlgebra.norm_def]
    simp [eta] <;> ring
  rw [←D5ActualGuard.guard_map,H,Heta]
theorem finite_data (d A:ℤ)(wr wi:Fin 3→ℤ)(er ei:ℤ)(p:ℕ)(hp:p.Prime)
    (hBad:¬p∣(bad d A wr wi er ei).natAbs):
    letI:Fact p.Prime:=⟨hp⟩
    ∃ z:Fin 6→ZMod p,good p (family d A wr wi er ei) z:=by
  letI:Fact p.Prime:=⟨hp⟩
  let φ:ℤ→+*ZMod p:=Int.castRingHom (ZMod p)
  have H:φ (bad d A wr wi er ei)≠0:=by
    intro E
    apply hBad
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp E)
  rw [bad_eval] at H
  have HW:QuadraticAlgebra.norm (triNorm (φ d) (φ A) (w φ A wr wi))≠0:=(mul_ne_zero_iff.mp H).2
  have HE:QuadraticAlgebra.norm (eta φ A er ei)≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).2
  have HA:φ A≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).1).2
  have Hd:φ d≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).1).1).2
  have H210:(210:ZMod p)≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp H).1).1).1).1
  have hgt:9<p:=by
    by_contra! E
    have Hdiv:p∣210:=by interval_cases p <;> first | decide | exact False.elim ((by decide : ¬Nat.Prime _) hp)
    exact H210 ((ZMod.natCast_eq_zero_iff 210 p).2 Hdiv)
  have H2:(2:ZMod p)≠0:=by
    intro H2
    have D:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).1 H2
    exact (by omega:¬p≤2) (Nat.le_of_dvd (by decide) D)
  have H3:(3:ZMod p)≠0:=by
    intro H3
    have D:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).1 H3
    exact (by omega:¬p≤3) (Nat.le_of_dvd (by decide) D)
  have hcard:9<Fintype.card (ZMod p):=by rw [ZMod.card];exact hgt
  obtain ⟨z,hm,he,i,j,hij⟩:=common_finite (φ d) (φ A) (w φ A wr wi) (eta φ A er ei) Hd HA H2 H3 HE HW hcard
  refine ⟨z,?_⟩
  intro l
  fin_cases l
  · refine ⟨idx.symm (i,j),?_⟩
    change MvPolynomial.eval₂ φ z (family d A wr wi er ei 0 (idx.symm (i,j)))≠0
    simp [family]
    rw [eval_minor]
    exact hij
  · refine ⟨0,?_⟩
    change MvPolynomial.eval₂ φ z (family d A wr wi er ei 1 0)≠0
    simp [family]
    rw [eval_m]
    exact hm
  · refine ⟨0,?_⟩
    change MvPolynomial.eval₂ φ z (family d A wr wi er ei 2 0)≠0
    simp [family]
    rw [eval_e]
    exact he
#print axioms bad_eval
#print axioms finite_data
end
end D5AtlasRawGuardFamily




