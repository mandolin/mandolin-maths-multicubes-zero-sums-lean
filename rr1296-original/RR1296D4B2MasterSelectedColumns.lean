import RR1296D4B2MasterRawSimple
import RR1296D3ActualMonomialBasis
import RR1296D3ActualOriginInfinityBlocks
namespace RR1296D4B2MasterSelectedColumns
open Multicubes RR1296D3Bridge RR1296D3ActualMonomialBasis RR1296D3ActualOriginInfinityBlocks RR1296D4B2MasterRawSimple
set_option maxHeartbeats 1000000
def adjustedMonomial (b:RRLabel)(g:Fin 9)(j:Fin (rrColumnCount (rrN b))):Nat×Nat:=
 let m:=pickedMonomial b j
 (if g.val=1 then m.1+23-rrN b else m.1,m.2)
lemma adjustedMonomial_mem (b:RRLabel)(g:Fin 9)(j:Fin (rrColumnCount (rrN b))):
 adjustedMonomial b g j ∈ rrMonomials 23:=by
 have hb:=pickedMonomial_admissible b j
 have hn:=rrN_le_23 b
 apply (actual_monomial_mem 23 _ _ (by decide)).mpr
 split <;> omega
lemma masterIndex_exists (b:RRLabel)(g:Fin 9)(j:Fin (rrColumnCount (rrN b))):
 ∃k:Fin 66,masterMon k=adjustedMonomial b g j:=by
 obtain ⟨k,hk,he⟩:=List.mem_iff_getElem.mp (adjustedMonomial_mem b g j)
 have len: (rrMonomials 23).length=66:=rrMasterMonomials_count
 refine ⟨⟨k,by omega⟩,?_⟩
 unfold masterMon
 change ((rrMonomials 23)[k]?).getD (0,0)=_
 rw [List.getElem?_eq_getElem hk]
 exact he
noncomputable def masterIndex (b:RRLabel)(g:Fin 9)(j:Fin (rrColumnCount (rrN b))):Fin 66:=
 Classical.choose (masterIndex_exists b g j)
lemma masterIndex_correct (b:RRLabel)(g:Fin 9)(j:Fin (rrColumnCount (rrN b))):
 masterMon (masterIndex b g j)=adjustedMonomial b g j:=Classical.choose_spec (masterIndex_exists b g j)
variable {K:Type*}[Field K]
lemma selected_row_entry (u i:K)(b:RRLabel)(g:Fin 9)(h:Nat)(j:Fin (rrColumnCount (rrN b))):
 rrFixedJet u i g.val h (masterMon (masterIndex b g j)).1 (masterMon (masterIndex b g j)).2=
 rrChartFixedEntry u i (rrN b) g h (pickedMonomial b j).1 (pickedMonomial b j).2:=by
 rw [masterIndex_correct]
 rfl
#print axioms masterIndex_exists
#print axioms masterIndex_correct
#print axioms selected_row_entry
end RR1296D4B2MasterSelectedColumns
