import D5SeedFiberProof
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

namespace D5SeedAlgebra
open D5InitialSeed D5SeedFiber Polynomial
variable {K:Type*}[Field K]

theorem sq_mem_integral (L:Subfield K)(c:K)(h:c^2∈L) : IsIntegral L c := by
  let a:L := ⟨c^2,h⟩
  refine ⟨Polynomial.X^2-Polynomial.C a,monic_X_pow_sub_C a (by decide),?_⟩
  simp [a]
  change c^2-c^2=0
  ring

theorem seed_coordinates_integral (L:Subfield K)(c r w:K)(hV:V (seed c r w)≠0)
    (hU:U (seed c r w)/V (seed c r w)∈L)
    (hX:D5InitialSeed.X (seed c r w)/V (seed c r w)∈L)
    (hY:Y (seed c r w)/V (seed c r w)∈L)
    (hZ:Z (seed c r w)/V (seed c r w)∈L) :
    IsIntegral L c ∧ IsIntegral L r ∧ IsIntegral L w := by
  obtain ⟨HU,HZ,HR⟩:=seed_ratio_inverse c r w hV
  have hc2:c^2∈L:=by
    have H:=L.neg_mem hU
    rwa [HU,neg_neg] at H
  have hc:=sq_mem_integral L c hc2
  have hw:w∈L:=HZ ▸ hZ
  have hxi:IsIntegral L (D5InitialSeed.X (seed c r w)/V (seed c r w)) :=
    isIntegral_algebraMap (x:=(⟨_,hX⟩:L))
  have hyi:IsIntegral L (Y (seed c r w)/V (seed c r w)) :=
    isIntegral_algebraMap (x:=(⟨_,hY⟩:L))
  refine ⟨hc,?_,isIntegral_algebraMap (x:=(⟨_,hw⟩:L))⟩
  rw [HR]
  exact hyi.add (hc.mul hxi)

theorem seed_quadratic_extension (L:Subfield K)(c r w:K)(hV:V (seed c r w)≠0)
    (hU:U (seed c r w)/V (seed c r w)∈L)
    (hX:D5InitialSeed.X (seed c r w)/V (seed c r w)∈L)
    (hY:Y (seed c r w)/V (seed c r w)∈L)
    (hZ:Z (seed c r w)/V (seed c r w)∈L) :
    ∃ E:IntermediateField L K, c∈E ∧ r∈E ∧ w∈E ∧ FiniteDimensional L E ∧ Module.finrank L E≤2 := by
  obtain ⟨HU,HZ,HR⟩:=seed_ratio_inverse c r w hV
  have hc2:c^2∈L:=by
    have H:=L.neg_mem hU
    rwa [HU,neg_neg] at H
  have hc:=sq_mem_integral L c hc2
  let E:=IntermediateField.adjoin L ({c}:Set K)
  have hce:c∈E:=IntermediateField.subset_adjoin L ({c}:Set K) (Set.mem_singleton c)
  have hxe:D5InitialSeed.X (seed c r w)/V (seed c r w)∈E :=
    E.algebraMap_mem (⟨_,hX⟩:L)
  have hye:Y (seed c r w)/V (seed c r w)∈E :=
    E.algebraMap_mem (⟨_,hY⟩:L)
  have hwe:w∈E:= E.algebraMap_mem (⟨_,HZ ▸ hZ⟩:L)
  refine ⟨E,hce,?_,hwe,IntermediateField.adjoin.finiteDimensional hc,?_⟩
  · rw [HR]
    exact E.add_mem hye (E.mul_mem hce hxe)
  · change Module.finrank L (IntermediateField.adjoin L {c})≤2
    rw [IntermediateField.adjoin.finrank hc]
    let a:L:=⟨c^2,hc2⟩
    let p:Polynomial L:=Polynomial.X^2-Polynomial.C a
    have hm:p.Monic:=monic_X_pow_sub_C a (by decide)
    have he:aeval c p=0:=by
      simp only [p,map_sub,map_pow,aeval_X,aeval_C]
      change c^2-c^2=0
      ring
    have hd:=natDegree_le_of_dvd (minpoly.dvd L c he) hm.ne_zero
    simpa [p,natDegree_X_pow_sub_C] using hd

#print axioms seed_quadratic_extension
#print axioms sq_mem_integral
#print axioms seed_coordinates_integral
end D5SeedAlgebra
