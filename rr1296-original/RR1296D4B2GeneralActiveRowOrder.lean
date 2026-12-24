import RR1296D4B2ActualGeneralActiveRowsScale
import RR1296D3RowLength
namespace RR1296D4B2GeneralActiveRowOrder
open Multicubes D6ActualVmat D6Tag1CenteredPhysical D6Tag1PhysicalVmat RR1296D3RowLength
set_option maxHeartbeats 1200000
def fixedDescriptors (b:RRLabel):List (Nat×Nat):=
 (List.finRange 9).flatMap fun g=>(List.range (rrSelectedRows b g)).map fun h=>(g.val,h)
def activeDescriptors:List (Nat×Nat):=
 (List.finRange 4).flatMap fun g=>(List.range (rrVariableRows g)).map fun h=>(9+g.val,h)
lemma full_descriptor_append (b:RRLabel):rrChartRows b=fixedDescriptors b++activeDescriptors:=rfl
lemma active_descriptor_length:activeDescriptors.length=18:=by decide
lemma fixed_descriptor_length (b:RRLabel):(fixedDescriptors b).length+18=rrRowCount (rrN b):=by
 have h:=actual_rows_length b
 rw [full_descriptor_append,List.length_append,active_descriptor_length] at h
 exact h
lemma active_descriptor_read (g:Fin 4)(h:Fin (width g)):
 activeDescriptors.getD (row g h).val (0,0)=(9+g.val,h.val):=by
 fin_cases g <;> fin_cases h <;> decide
lemma actual_active_index (b:RRLabel)(g:Fin 4)(h:Fin (width g)):
 ∃ r:Fin (rrRowCount (rrN b)),r.val=(fixedDescriptors b).length+(row g h).val ∧
 (rrChartRows b).getD r.val (0,0)=(9+g.val,h.val):=by
 have hlen:=fixed_descriptor_length b
 let k:Nat:=(fixedDescriptors b).length+(row g h).val
 have hk:k<rrRowCount (rrN b):=by unfold k;have H:=(row g h).isLt;omega
 refine ⟨⟨k,hk⟩,rfl,?_⟩
 rw [full_descriptor_append]
 change ((fixedDescriptors b++activeDescriptors)[k]?).getD (0,0)=_
 rw [List.getElem?_append_right (by dsimp [k];omega)]
 have H:k-(fixedDescriptors b).length=(row g h).val:=by dsimp [k];omega
 rw [H]
 exact active_descriptor_read g h
#print axioms fixed_descriptor_length
#print axioms active_descriptor_read
#print axioms actual_active_index
end RR1296D4B2GeneralActiveRowOrder

