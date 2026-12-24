import D5GeneralSquareCRT
namespace D5FactorUnitBridge
open Polynomial
variable {K:Type*}[Field K]

/-- Quotient from an actual parent polynomial to any true factor. -/
noncomputable def factorMap (P f:Polynomial K)(h:f∣P):AdjoinRoot P→+*AdjoinRoot f:=
  AdjoinRoot.map (RingHom.id K) P f (by simpa using h)

theorem factorMap_mk (P f:Polynomial K)(h:f∣P)(q:Polynomial K):
    factorMap P f h (AdjoinRoot.mk P q)=AdjoinRoot.mk f q:=by
  unfold factorMap AdjoinRoot.map
  rw [AdjoinRoot.lift_mk]
  change q.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f)=_
  rw [←AdjoinRoot.algebraMap_eq,←aeval_def,AdjoinRoot.aeval_eq]

theorem factor_unit (P f q:Polynomial K)(h:f∣P)(hu:IsUnit (AdjoinRoot.mk P q)):
    IsUnit (AdjoinRoot.mk f q):=by
  rw [←factorMap_mk P f h q]
  exact hu.map (factorMap P f h)

#print axioms factorMap_mk
#print axioms factor_unit
end D5FactorUnitBridge

