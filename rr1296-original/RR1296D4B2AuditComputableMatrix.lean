import RR1296D4B2ActualLabelFrozenRawMatrix
namespace RR1296D4B2AuditComputableMatrix
open Matrix Multicubes RR1296D4B2MasterSelectedColumns RR1296D4B2MasterRawSimple RR1296D4B2MasterAllRows RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2OldRowsFromCKernel RR1296D4B2MasterRawSixEval RR1296D4B2FullPhysicalSplit RR1296D4B2MasterModSample RR1296D4B2ActualPivotScalarReduction RR1296D4B2ActualRawPivotGood
set_option maxHeartbeats 800000
lemma masterMon_inj:Function.Injective masterMon:=by
 change ∀ j k:Fin 66,masterMon j=masterMon k→j=k
 decide +kernel
def fastIndex (b:RRLabel)(g:Fin 9)(j:Fin (rrColumnCount (rrN b))):Fin 66:=
 ⟨(rrMonomials 23).idxOf (adjustedMonomial b g j),by
  have h:=List.idxOf_lt_length_of_mem (adjustedMonomial_mem b g j)
  have H:(rrMonomials 23).length=66:=by decide
  omega⟩
lemma fastIndex_correct (b:RRLabel)(g:Fin 9)(j:Fin (rrColumnCount (rrN b))):
 masterMon (fastIndex b g j)=adjustedMonomial b g j:=by
 unfold masterMon
 change ((rrMonomials 23)[(rrMonomials 23).idxOf (adjustedMonomial b g j)]?).getD (0,0)=_
 rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (adjustedMonomial_mem b g j))]
 simp [List.getElem_idxOf]
lemma fastIndex_eq (b:RRLabel)(g:Fin 9)(j:Fin (rrColumnCount (rrN b))):fastIndex b g j=masterIndex b g j:=
 masterMon_inj ((fastIndex_correct b g j).trans (masterIndex_correct b g j).symm)
def fastFrozen (b:RRLabel):RawM (f:=nfix b) (n:=rankWidth b):=
 fun r j=>wholeRaw (fgroup b r).val (fdesc b r).2 (fastIndex b (fgroup b r) (cCol b j))
lemma fastFrozen_eq (b:RRLabel):fastFrozen b=frozenRawMatrix b:=by
 funext r j
 unfold fastFrozen frozenRawMatrix
 rw [fastIndex_eq]
def fastSample (b:RRLabel)(r:Fin (nfix b))(j:Fin (rankWidth b)):Fin 6→Sample:=reduceRaw (fastFrozen b r j)
lemma fastSample_eq (b:RRLabel)(r:Fin (nfix b))(j:Fin (rankWidth b)):
 fastSample b r j=reduceRaw (frozenRawMatrix b r j):=by rw [fastSample,fastFrozen_eq]
#print axioms masterMon_inj
#print axioms fastFrozen_eq
#print axioms fastSample_eq
end RR1296D4B2AuditComputableMatrix
