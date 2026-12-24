import RR1296D4B2MasterModQuarticTable0
import RR1296D4B2MasterModQuarticTable1
import RR1296D4B2QuarticProductSemantic
namespace RR1296D4B2MasterModQuartic
open Multicubes RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterRawSimple RR1296D4B2MasterRawWeier RR1296D4B2QuarticProductSemantic
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def mD (r:Bool):Fin 4→Sample:=if r then RR1296D4B2MasterModQuarticTable1.D else RR1296D4B2MasterModQuarticTable0.D
def mZ (r:Bool):Fin 4→Sample:=if r then RR1296D4B2MasterModQuarticTable1.Z else RR1296D4B2MasterModQuarticTable0.Z
lemma modQCoeff (r:Bool)(a:Fin 29)(b:Fin 5)(k:Fin 4):
 modRaw (qLook r a b k)=rrFourMonomialCoeff (mD r) (mZ r) a.val b.val k:=by
 cases r
 · exact RR1296D4B2MasterModQuarticTable0.productModCoeff a b k
 · exact RR1296D4B2MasterModQuarticTable1.productModCoeff a b k
def qView (r:Bool)(h:Fin 8)(j:Fin 66):Sample:=
 let a:=(masterMon j).1
 let b:=(masterMon j).2
 if hh:h.val<4 then modRaw (qLook r ⟨a,by have H:=masterMon_bounds j;omega⟩ ⟨b,by have H:=masterMon_bounds j;omega⟩ ⟨h.val,hh⟩)
 else
  (2*(a:Sample))*modRaw (qLook r ⟨a-1,by have H:=masterMon_bounds j;omega⟩ ⟨b+2,by have H:=masterMon_bounds j;omega⟩ ⟨h.val-4,by omega⟩)
    +(b:Sample)*modRaw (qLook r ⟨a+5,by have H:=masterMon_bounds j;omega⟩ ⟨b-1,by have H:=masterMon_bounds j;omega⟩ ⟨h.val-4,by omega⟩)
lemma view0_exact:∀h:Fin 8,∀j:Fin 66,modRaw (qRawLook false h j)=qView false h j:=by decide +kernel
lemma view1_exact:∀h:Fin 8,∀j:Fin 66,modRaw (qRawLook true h j)=qView true h j:=by decide +kernel
lemma qView_correct (r:Bool)(h:Fin 8)(j:Fin 66):
 qView r h j=rrQuarticComputable 42704 (if r then 7 else 6) h.val (masterMon j).1 (masterMon j).2:=by
 by_cases H:h.val<4
 · simp only [qView,dif_pos H,modQCoeff]
   cases r <;> simp [rrQuarticComputable,H,mD,mZ,RR1296D4B2MasterModQuarticTable0.D,RR1296D4B2MasterModQuarticTable1.D,RR1296D4B2MasterModQuarticTable0.Z,RR1296D4B2MasterModQuarticTable1.Z]
 · have H':h.val-4<4:=by omega
   simp only [qView,dif_neg H,modQCoeff]
   cases r <;> simp [rrQuarticComputable,H,H',mD,mZ,RR1296D4B2MasterModQuarticTable0.D,RR1296D4B2MasterModQuarticTable1.D,RR1296D4B2MasterModQuarticTable0.Z,RR1296D4B2MasterModQuarticTable1.Z]
lemma quarticRaw_mod (r:Bool)(h:Fin 8)(j:Fin 66):
 modRaw (qRawLook r h j)=rrFixedJet 42704 17682 (if r then 7 else 6) h.val (masterMon j).1 (masterMon j).2:=by
 rw [rrFixedComputable_eq _ _ _ _ _ _ (by omega)]
 cases r
 · rw [view0_exact,qView_correct];rfl
 · rw [view1_exact,qView_correct];rfl
#print axioms modQCoeff
#print axioms quarticRaw_mod
end RR1296D4B2MasterModQuartic

