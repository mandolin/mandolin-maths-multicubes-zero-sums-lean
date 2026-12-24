import D5D2DeepApprox
namespace D5D2DeepCoeffs
open Polynomial D5NormCoeffExact D5NormDivisibility D5CubicAdjActual
variable {R:Type*}[CommRing R][Nontrivial R]

private theorem cube_map (I:Ideal R)(d:R):
    (cubicP d).map (Ideal.Quotient.mk I)=cubicP (Ideal.Quotient.mk I d):=by simp [cubicP]

noncomputable def deepReduce (I:Ideal R)(d:R):
    (AdjoinRoot (cubicP d) ⧸ I.map (AdjoinRoot.of (cubicP d))) ≃+*
      AdjoinRoot (cubicP (Ideal.Quotient.mk I d)) :=
  (AdjoinRoot.quotEquivQuotMap (cubicP d) I).toRingEquiv.trans
    (AdjoinRoot.mapRingEquiv (RingEquiv.refl _) _ _
      (by change Associated (Polynomial.map (RingHom.id _) ((cubicP d).map (Ideal.Quotient.mk I))) _; rw [Polynomial.map_id,cube_map]))

/-- The actual AdjoinRoot ideal quotient reads the original three
    coefficients modulo the same prescribed ideal. -/
theorem quotient_quad (I:Ideal R)(d r a e:R):
    deepReduce I d
      (Ideal.Quotient.mk (I.map (AdjoinRoot.of (cubicP d)))
        (AdjoinRoot.mk (cubicP d) (quad r a e)))=
    AdjoinRoot.mk (cubicP (Ideal.Quotient.mk I d))
      (quad (Ideal.Quotient.mk I r) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I e)) :=by
  let q:= (cubicP d).map (Ideal.Quotient.mk I)
  let e1 : (AdjoinRoot (cubicP d) ⧸ I.map (AdjoinRoot.of (cubicP d))) ≃+* AdjoinRoot q :=
    (AdjoinRoot.quotEquivQuotMap (cubicP d) I).toRingEquiv
  let e2:=AdjoinRoot.mapRingEquiv (RingEquiv.refl (R ⧸ I)) q (cubicP (Ideal.Quotient.mk I d))
    (by change Associated (Polynomial.map (RingHom.id _) q) _; rw [Polynomial.map_id]; exact (cube_map I d) ▸ Associated.refl q)
  change e2 (e1 (Ideal.Quotient.mk (I.map (AdjoinRoot.of (cubicP d))) (AdjoinRoot.mk (cubicP d) (quad r a e))))=_
  have He:e1 (Ideal.Quotient.mk (I.map (AdjoinRoot.of (cubicP d))) (AdjoinRoot.mk (cubicP d) (quad r a e)))=
      AdjoinRoot.mk q ((quad r a e).map (Ideal.Quotient.mk I)):=AdjoinRoot.quotEquivQuotMap_apply_mk (cubicP d) (quad r a e) I
  rw [He]
  change AdjoinRoot.map (RingHom.id (R ⧸ I)) q (cubicP (Ideal.Quotient.mk I d)) (by rw [Polynomial.map_id]; change _ ∣ (cubicP d).map (Ideal.Quotient.mk I); rw [cube_map]) (AdjoinRoot.mk q ((quad r a e).map (Ideal.Quotient.mk I)))=_
  simp only [AdjoinRoot.map,AdjoinRoot.lift_mk]
  rw [←Polynomial.eval₂_map,Polynomial.map_id]
  have H: (quad r a e).map (Ideal.Quotient.mk I)=quad (Ideal.Quotient.mk I r) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I e):=by simp [quad]
  rw [H,←AdjoinRoot.algebraMap_eq,←aeval_def,AdjoinRoot.aeval_eq]

/-- If two p-adic cubic representatives agree in the extended ideal
    quotient, each original ordered coefficient agrees modulo the ideal. -/
theorem deep_coeffs (I:Ideal R)[Nontrivial (R ⧸ I)](d r a e x y z:R)
    (h:AdjoinRoot.mk (cubicP d) (quad r a e)-AdjoinRoot.mk (cubicP d) (quad x y z)∈
      I.map (AdjoinRoot.of (cubicP d))):
    Ideal.Quotient.mk I r=Ideal.Quotient.mk I x ∧
    Ideal.Quotient.mk I a=Ideal.Quotient.mk I y ∧
    Ideal.Quotient.mk I e=Ideal.Quotient.mk I z:=by
  have H:=Ideal.Quotient.eq.mpr h
  have H':=(congrArg (deepReduce I d) H)
  rw [quotient_quad,quotient_quad] at H'
  exact mk_quad_inj _ _ _ _ _ _ _ H'

/-- A prescribed cubic representative whose reduced norm is a scalar
    unit has a unit residue in precisely the extended ideal quotient. -/
theorem residue_quad_unit (I:Ideal R)[Nontrivial (R ⧸ I)](d r a e:R)
    (h:IsUnit (N (Ideal.Quotient.mk I d) (Ideal.Quotient.mk I r)
       (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I e))):
    IsUnit (Ideal.Quotient.mk (I.map (AdjoinRoot.of (cubicP d)))
      (AdjoinRoot.mk (cubicP d) (quad r a e))):=by
  let red:=deepReduce I d
  have H:IsUnit (red (Ideal.Quotient.mk (I.map (AdjoinRoot.of (cubicP d)))
      (AdjoinRoot.mk (cubicP d) (quad r a e)))):=by
    rw [show red _ = _ from quotient_quad I d r a e]
    exact quad_unit _ _ _ _ h
  have HH:=H.map red.symm.toRingHom
  change IsUnit (red.symm (red _)) at HH
  rwa [red.symm_apply_apply] at HH

#print axioms quotient_quad
#print axioms deep_coeffs
#print axioms residue_quad_unit
end D5D2DeepCoeffs
