import RR1296D3AffinePointLocalRing
namespace RR1296D3LocalPointCofactor
open Polynomial RR1296D3AffinePointIdeal RR1296D3AffinePointLocalRing
universe u
variable {K : Type u} [Field K]
variable (p : Polynomial (Polynomial K)) (a c : K) (h : p.eval₂ (evalRingHom a) c = 0)
noncomputable abbrev pointLocalMap := algebraMap (AdjoinRoot p) (PointLocal p a c h)
theorem point_map_unit (x : AdjoinRoot p) (hx : pointEval p a c h x ≠ 0) : IsUnit (pointLocalMap p a c h x) :=
  IsLocalization.map_units (PointLocal p a c h) (⟨x,hx⟩ : (pointPrime p a c h).primeCompl)
theorem principal_from_cofactor_s (A B : AdjoinRoot p)
    (H : (pointZ p-pointConst p c)*A=(pointS p-pointConst p a)*B)
    (hA : pointEval p a c h A ≠ 0) :
    IsLocalRing.maximalIdeal (PointLocal p a c h) = Ideal.span {pointLocalMap p a c h (pointS p-pointConst p a)} := by
  let f := pointLocalMap p a c h
  let s:=pointS p-pointConst p a
  let z:=pointZ p-pointConst p c
  have hh : f z*f A=f s*f B := by simpa only [map_mul] using congrArg f H
  obtain ⟨u,hu⟩ := point_map_unit p a c h A hA
  change (↑u : PointLocal p a c h)=f A at hu
  have hd : f s ∣ f z := by
    refine ⟨f B*↑u⁻¹,?_⟩
    calc
      f z = f z*(f A)*↑u⁻¹ := by rw [←hu,mul_assoc,Units.mul_inv,mul_one]
      _ = f s*(f B*↑u⁻¹) := by rw [hh,mul_assoc]
  rw [maximalIdeal_generators]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hz
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hz
      subst x
      exact Ideal.mem_span_singleton.mpr hd
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Ideal.subset_span (by simp)
theorem principal_from_cofactor_z (A B : AdjoinRoot p)
    (H : (pointZ p-pointConst p c)*A=(pointS p-pointConst p a)*B)
    (hB : pointEval p a c h B ≠ 0) :
    IsLocalRing.maximalIdeal (PointLocal p a c h) = Ideal.span {pointLocalMap p a c h (pointZ p-pointConst p c)} := by
  let f := pointLocalMap p a c h
  let s:=pointS p-pointConst p a
  let z:=pointZ p-pointConst p c
  have hh : f z*f A=f s*f B := by simpa only [map_mul] using congrArg f H
  obtain ⟨u,hu⟩ := point_map_unit p a c h B hB
  change (↑u : PointLocal p a c h)=f B at hu
  have hd : f z ∣ f s := by
    refine ⟨f A*↑u⁻¹,?_⟩
    calc
      f s = f s*(f B)*↑u⁻¹ := by rw [←hu,mul_assoc,Units.mul_inv,mul_one]
      _ = f z*(f A*↑u⁻¹) := by rw [←hh,mul_assoc]
  rw [maximalIdeal_generators]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hz
    · exact Ideal.mem_span_singleton.mpr hd
    · rw [Set.mem_singleton_iff] at hz
      subst x
      exact Ideal.subset_span (by simp)
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Ideal.subset_span (by simp)
#print axioms principal_from_cofactor_s
#print axioms principal_from_cofactor_z
end RR1296D3LocalPointCofactor
