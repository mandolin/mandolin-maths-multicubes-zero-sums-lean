import RR1296D4B2AuditFourUnits
namespace RR1296D4B2AuditCompactTail
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditFourUnits
local instance : Std.Associative fourMul:=⟨four_assoc⟩
local instance : Std.Commutative fourMul:=⟨four_comm⟩
lemma compact_tail_step (s p pi a b c:Four)(hp:fourMul p pi=oneF):
 fourSub (fourMul (fourMul s p) (fourMul s a)) (fourMul (fourMul s b) (fourMul s c))=
 fourMul (fourMul (fourMul s s) p) (fourSub a (fourMul b (fourMul c pi))):=by
 rw [four_distrib]
 congr 1
 · ac_rfl
 · calc
    _=fourMul (fourMul s s) (fourMul b c):=by ac_rfl
    _=fourMul (fourMul s s) (fourMul (fourMul b c) (fourMul p pi)):=by rw [hp,four_one]
    _=_:=by ac_rfl
lemma compact_next_units (s p:Four)(hs:allUnits s=true)(hp:allUnits p=true):
 allUnits (fourMul (fourMul s s) p)=true:=units_mul _ _ (units_mul _ _ hs hs) hp
#print axioms compact_tail_step
#print axioms compact_next_units
end RR1296D4B2AuditCompactTail
