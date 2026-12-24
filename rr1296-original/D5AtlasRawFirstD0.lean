import D5AtlasRawAxes
namespace D5AtlasRawFirstD0
open D5AtlasRawAxes D5RayMove
variable {R:Type*}[CommRing R]
theorem d0_first_units (P0:Fin 5→R)(q0 c r w:R)
    (hP:∀ i,P0 i= -q0*Araw c r w i)(hq:IsUnit q0)
    (hu:IsUnit (P0 0+P0 1))(hc:IsUnit c)(hr:IsUnit r)(h12:IsUnit (12:R)):
    let Q:=rawFirst P0 1 0
    IsUnit (rawD P0 1 0) ∧ IsUnit (Q 0+Q 2) ∧ IsUnit (Q 1+Q 3):=by
  have H:=d0_axis_guards P0 q0 c r w hP hq hu hc hr h12
  rw [second_axis] at H
  refine ⟨?_,?_,?_⟩
  · simpa [rawD] using hu
  · simpa [U,swap13,add_comm] using H.1
  · simpa [V,swap13] using H.2.1

theorem d0_first_units_from_initial (P0:Fin 5→R)(q0 c r w:R)
    (hP:∀ i,P0 i= -q0*Araw c r w i)(hq:IsUnit q0)
    (hA:IsUnit (Araw c r w 0+Araw c r w 1))(hc:IsUnit c)(hr:IsUnit r)(h12:IsUnit (12:R)):
    let Q:=rawFirst P0 1 0
    IsUnit (rawD P0 1 0) ∧ IsUnit (Q 0+Q 2) ∧ IsUnit (Q 1+Q 3):=by
  have hu:IsUnit (P0 0+P0 1):=by
    rw [hP,hP,←mul_add]
    exact hq.neg.mul hA
  exact d0_first_units P0 q0 c r w hP hq hu hc hr h12
#print axioms d0_first_units_from_initial
end D5AtlasRawFirstD0

