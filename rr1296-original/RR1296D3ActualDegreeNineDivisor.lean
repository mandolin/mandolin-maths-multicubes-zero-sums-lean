import RR1296D3ActualPointDivisor
import RR1296D3ActualStalkFixedSingle
namespace RR1296D3ActualDegreeNineDivisor
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor
open RR1296D3ActualSupportMass RR1296D3ActiveCurvePoints RR1296D3AllLabelFixedWitnesses RR1296D3ActualStalkFixedSingle RR1296D3Quartic
open scoped BigOperators
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
theorem origin_point_eq (u : K) (hu : u^3=2) : 4*(-u/2)^3=(0:K)^6-1 := by
  rw [show 4*(-u/2)^3= -(u^3)/2 by ring,hu]; norm_num
theorem infinity_point_eq (u : K) (hu : u^3=2) : 4*(u/2)^3=1 := by
  rw [show 4*(u/2)^3=u^3/2 by ring,hu]; norm_num
theorem ramified_point_eq (a : K) (ha : a^6=1) : 4*(0:K)^3=a^6-1 := by simp [ha]
noncomputable def actualEffectiveDivisor (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) : ↥(actualCurve K) →₀ ℤ := by
  classical
  let F := fixedData u hu
  exact pointDiv (fChart K (finitePoint 0 (-u/2) (origin_point_eq u hu))) (3*(b.1 0).val : ℤ) +
    pointDiv (iChart K (infinityPoint (u/2) (infinity_point_eq u hu))) (3*(b.1 1).val : ℤ) +
    weierPointDivisor u i hu hi 2 (b.1 2).val + weierPointDivisor u i hu hi 3 (b.1 3).val +
    pointDiv (fChart K (finitePoint (-1:K) 0 (ramified_point_eq (-1:K) (by norm_num)))) (b.2 0).val +
    pointDiv (fChart K (finitePoint F.a 0 (ramified_point_eq F.a (RR1296D3ActualStalkFixedSingle.quadratic_sixth F.a F.hq)))) (b.2 1).val +
    pointDiv (fChart K (finitePoint F.a' 0 (ramified_point_eq F.a' (RR1296D3ActualStalkFixedSingle.quadratic_sixth F.a' F.hq')))) (b.2 1).val +
    quarticPointDivisor u hu 6 (qOrder b 6) + quarticPointDivisor u hu 7 (qOrder b 7) +
    pointDiv (fChart K (finitePoint (1:K) 0 (ramified_point_eq (1:K) (by norm_num)))) (rrL b) +
    ∑ g : Fin 4, activePointDivisor x y hg g
noncomputable def actualDegreeNineDivisor (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) : ↥(actualCurve K) →₀ ℤ :=
  rrN b • infinityPointDivisor - actualEffectiveDivisor u i x y b hu hi hg
theorem actualEffectiveDivisor_degree (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) :
    pointDegree (actualEffectiveDivisor u i x y b hu hi hg)=(actualSupportMass u i y b : ℤ) := by
  classical
  unfold actualEffectiveDivisor actualSupportMass
  simp only [map_add,map_sum,pointDegree_pointDiv,weierPointDivisor_degree,quarticPointDivisor_degree,activePointDivisor_degree]
  rw [weierSupportCount_eq u i 2 hu hi,weierSupportCount_eq u i 3 hu hi,quarticSupportCount_eq u 6 hu,quarticSupportCount_eq u 7 hu]
  simp_rw [activeSupportCount_eq x y _ hg]
  push_cast
  ring
theorem actualDegreeNineDivisor_degree (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) : pointDegree (actualDegreeNineDivisor u i x y b hu hi hg)=9 := by
  unfold actualDegreeNineDivisor
  rw [map_sub,map_nsmul,infinityPointDivisor_degree,actualEffectiveDivisor_degree]
  have H := actualWeightedDegreeNine u i x y b hu hi hg
  rw [infinitySupportCount_eq] at H
  simpa [nsmul_eq_mul,mul_comm] using H
#print axioms actualEffectiveDivisor_degree
#print axioms actualDegreeNineDivisor_degree
end RR1296D3ActualDegreeNineDivisor
