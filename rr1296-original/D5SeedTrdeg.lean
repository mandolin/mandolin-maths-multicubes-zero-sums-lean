import D5SeedAlgebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

namespace D5SeedTrdeg
open D5InitialSeed D5SeedAlgebra
open AlgebraicIndependent
universe u v
variable {K:Type v}[Field K]
variable {F:Type u}[Field F]

theorem seed_trdeg_bound (L:Subfield K)
    [Algebra F L][Algebra F K][IsScalarTower F L K]
    (c r w:K)(hV:V (seed c r w)≠0)
    (hU:U (seed c r w)/V (seed c r w)∈L)
    (hX:X (seed c r w)/V (seed c r w)∈L)
    (hY:Y (seed c r w)/V (seed c r w)∈L)
    (hZ:Z (seed c r w)/V (seed c r w)∈L) :
    ∃ E:IntermediateField L K,c∈E ∧ r∈E ∧ w∈E ∧
      FiniteDimensional L E ∧ Module.finrank L E≤2 ∧
      Algebra.trdeg F E = Algebra.trdeg F L := by
  obtain ⟨E,hc,hr,hw,hfin,hdeg⟩:=seed_quadratic_extension L c r w hV hU hX hY hZ
  letI : FiniteDimensional L E := hfin
  letI : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
  refine ⟨E,hc,hr,hw,hfin,hdeg,?_⟩
  have H:=trdeg_add_eq F L (A:=E)
  have hz : Algebra.trdeg L E=0 := trdeg_eq_zero
  rw [hz,add_zero] at H
  exact H.symm

#print axioms seed_trdeg_bound
end D5SeedTrdeg
