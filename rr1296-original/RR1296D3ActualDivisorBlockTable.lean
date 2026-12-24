import RR1296D3ActualDegreeNineDivisor
import RR1296D3WeierDivisorVanish
import RR1296D3AllLabelActualStalk
namespace RR1296D3ActualDivisorBlockTable
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor
open RR1296D3ActualDegreeNineDivisor RR1296D3ActualSupportMass RR1296D3ActiveCurvePoints RR1296D3AllLabelFixedWitnesses RR1296D3ActualStalkFixedSingle RR1296D3Quartic
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualStalkBlockConditions RR1296D3AllLabelActualStalk RR1296D3WeierDivisorVanish RR1296D3ActualBlockDivisorVanish RR1296D3ActualStalkVanishing
open scoped BigOperators
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1500000
noncomputable def actualDivisorBlocks (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) : Fin 14 → (↥(actualCurve K) →₀ ℤ) := by
  classical
  let F := fixedData u hu
  exact ![pointDiv (fChart K (finitePoint 0 (-u/2) (origin_point_eq u hu))) (3*(b.1 0).val : ℤ),
    pointDiv (iChart K (infinityPoint (u/2) (infinity_point_eq u hu))) (3*(b.1 1).val : ℤ),
    weierPointDivisor u i hu hi 2 (b.1 2).val, weierPointDivisor u i hu hi 3 (b.1 3).val,
    pointDiv (fChart K (finitePoint (-1:K) 0 (ramified_point_eq (-1:K) (by norm_num)))) (b.2 0).val,
    pointDiv (fChart K (finitePoint F.a 0 (ramified_point_eq F.a (RR1296D3ActualStalkFixedSingle.quadratic_sixth F.a F.hq)))) (b.2 1).val,
    pointDiv (fChart K (finitePoint F.a' 0 (ramified_point_eq F.a' (RR1296D3ActualStalkFixedSingle.quadratic_sixth F.a' F.hq')))) (b.2 1).val,
    quarticPointDivisor u hu 6 (qOrder b 6), quarticPointDivisor u hu 7 (qOrder b 7),
    pointDiv (fChart K (finitePoint (1:K) 0 (ramified_point_eq (1:K) (by norm_num)))) (rrL b),
    activePointDivisor x y hg 0,activePointDivisor x y hg 1,activePointDivisor x y hg 2,activePointDivisor x y hg 3]
theorem actualDivisorBlocks_sum (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) :
    ∑ j : Fin 14, actualDivisorBlocks u i x y b hu hi hg j = actualEffectiveDivisor u i x y b hu hi hg := by
  classical
  simp [actualDivisorBlocks,actualEffectiveDivisor,Fin.sum_univ_succ,add_assoc]
def actualDivisorBlocksDisjoint (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) : Prop :=
  ∀ j k : Fin 14, j≠k → ∀ z : actualCurve K,
    actualDivisorBlocks u i x y b hu hi hg j z=0 ∨ actualDivisorBlocks u i x y b hu hi hg k z=0
#print axioms actualDivisorBlocks_sum
end RR1296D3ActualDivisorBlockTable
