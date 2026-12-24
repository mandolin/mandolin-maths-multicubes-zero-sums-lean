import D6SourceMultiRawPolySources
import D6SourceMultiUpperCursor
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceMultiCursor AtlasD6ActualNeutral
def fixedActualSize (m:Nat):Nat:=137*m+126*m+57+44*m+19
def actualRawPad {m:Nat}(r:Fin (fixedActualSize m)→ℤ):MultiRaw m→ℤ:=
 Sum.elim (fun p=>if h:p.2.val<263 then r ⟨(fixedLowerRead p.1 ⟨p.2.val,h⟩).val,by
  have hh: (fixedLowerRead p.1 ⟨p.2.val,h⟩).val < 137*m+126*m+57+44*m := (fixedLowerRead p.1 ⟨p.2.val,h⟩).isLt
  unfold fixedActualSize
  omega⟩ else neutral p.2)
  (fun k=>r ⟨137*m+126*m+k.val,by unfold fixedActualSize;have hk:=k.isLt;omega⟩)
def actualLateRaw {m:Nat}(r:Fin (fixedActualSize m)→ℤ)(k:Fin 19):ℤ:=
 r ⟨137*m+126*m+57+44*m+k.val,by unfold fixedActualSize;have hk:=k.isLt;omega⟩
theorem actualRawPad_lower {m:Nat}(r:Fin (fixedActualSize m)→ℤ)(i:Fin m)(j:Fin 263):
 localRawRead (actualRawPad r) i ⟨j.val,by omega⟩=
 r ⟨(fixedLowerRead i j).val,by unfold fixedActualSize;have hj:=(fixedLowerRead i j).isLt;omega⟩:=by
 simp [localRawRead,actualRawPad,j.isLt]
theorem actualRawPad_unused {m:Nat}(r:Fin (fixedActualSize m)→ℤ)(i:Fin m)(j:Fin 364)(h:263≤j.val):
 localRawRead (actualRawPad r) i j=neutral j:=by
 simp [localRawRead,actualRawPad,show ¬j.val<263 by omega]
theorem actualRawPad_upper {m:Nat}(r:Fin (fixedActualSize m)→ℤ)(k:Fin (57+44*m)):
 actualRawPad r (Sum.inr k)=r ⟨137*m+126*m+k.val,by unfold fixedActualSize;have hk:=k.isLt;omega⟩:=rfl
theorem fixedActualSize_count (m:Nat):fixedActualSize m=307*m+76:=by unfold fixedActualSize;omega
theorem actualLateRaw_last {m:Nat}(r:Fin (fixedActualSize m)→ℤ):
 actualLateRaw r 18=r ⟨fixedActualSize m-1,by unfold fixedActualSize;omega⟩:=by
 unfold actualLateRaw
 congr 1 <;> simp [fixedActualSize] <;> omega
#print axioms actualRawPad_lower
#print axioms actualRawPad_unused
#print axioms fixedActualSize_count
end AtlasD6SourceMultiCRT
