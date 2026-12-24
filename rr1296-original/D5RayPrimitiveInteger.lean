import D5RayUnitValuation
namespace D5RayPrimitiveInteger
open D5PadicSplitUnits D5RayPrimitiveScale D5RayUnitValuation
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- A genuine integer Bézout certificate of primitivity proves that
    every rational prime has a unit coordinate. -/
theorem primitive_has_unit (Q c:Fin 5→ℤ)(h:∑ i,c i*Q i=1):
    ∃ i,IsUnit (Q i:ZP):=by
  by_contra! H
  have H0 (i:Fin 5):PadicInt.toZMod (Q i:ZP)=0:=by
    by_contra E
    exact H i (unit_of_residue_ne_zero _ E)
  let e:ℤ→+*ZMod p:=PadicInt.toZMod.comp (Int.castRingHom ZP)
  have E:=congrArg e h
  rw [map_sum,map_one] at E
  have HX:∑ i,e (c i*Q i)=0:=by
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul]
    change e (c i)*PadicInt.toZMod (Q i:ZP)=0
    rw [H0,mul_zero]
  rw [HX] at E
  exact zero_ne_one E

/-- The exact original integer normalization Q produced by division
    by a common gcd is locally a unit multiple of any constructed
    integral representative P which already has a unit coordinate. -/
theorem actual_primitive_scale (Y Q c:Fin 5→ℤ)(d:ℤ)
    (hY:∀ i,Y i=d*Q i)(hPrim:∑ i,c i*Q i=1)
    (P:Fin 5→ZP)(s:KP)(hs:s≠0)
    (hP:∀ i,(Y i:KP)=s*(P i:KP))(hPunit:∃ i,IsUnit (P i)):
    ∃ u:ZPˣ,∀ i,P i=(u:ZP)*(Q i:ZP):=by
  obtain ⟨i,hi⟩:=primitive_has_unit (p:=p) Q c hPrim
  apply local_primitive_scale P (fun i=>(Q i:ZP)) ((d:KP)/s)
  · intro j
    have E:((Y j:ℤ):KP)=(d:KP)*(Q j:KP):=by exact_mod_cast hY j
    rw [hP j] at E
    change (P j:KP)=(d:KP)/s*(Q j:KP)
    field_simp
    linear_combination E
  · exact hPunit
  · exact ⟨i,hi⟩
#print axioms primitive_has_unit
#print axioms actual_primitive_scale
end D5RayPrimitiveInteger
