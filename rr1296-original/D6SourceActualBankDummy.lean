import D6SourceGenericLateFullLocal
import D6SourceMultiGeneralLateRawLocality
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6FourDLocality AtlasD6ActualLowerSession AtlasD6UniversalStart AtlasD6UniversalBank GammaActualAllFixedNat D6FormalActualPorts
noncomputable section
theorem actualLowerBankDummy (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(p:Bool)(d e:Fin 364→ℚ)(h:∀k,k.val<263→d k=e k):
 labelLateD (labelStartQ v) x T L d p=labelLateD (labelStartQ v) x T L e p ∧
 labelLateY (labelStartQ v) x T L d p=labelLateY (labelStartQ v) x T L e p ∧
 labelLateE (labelStartQ v) x T L d p=labelLateE (labelStartQ v) x T L e p:=by
 have hE:∀j,DenSupport Early ((labelStartQ v).pts.E j):=fun j=>by change DenSupport Early ((P v).E j);rw [pe v j];exact den_const _ _
 obtain ⟨hd,hy,he⟩:=labelLate_local_bank (labelStartQ v) x T L (labelPointX v) (labelPointY v) (labelPointZ v) hE p
 exact ⟨funext fun k=>(hd k).2 d e h,funext fun k=>(hy k).2 d e h,funext fun k=>(he k).2 d e h⟩
theorem actualLowerBankDummy_exponents (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(p:Bool)(d:Fin 364→ℚ)(i:Fin 364)(hi : (263 : Nat) ≤ i.val):
 (∀k,(labelLateD (labelStartQ v) x T L d p k).den i=0) ∧
 (∀k,(labelLateY (labelStartQ v) x T L d p k).den i=0) ∧
 (∀k,(labelLateE (labelStartQ v) x T L d p k).den i=0):=by
 have hE:∀j,DenSupport Early ((labelStartQ v).pts.E j):=fun j=>by change DenSupport Early ((P v).E j);rw [pe v j];exact den_const _ _
 obtain ⟨hd,hy,he⟩:=labelLate_local_bank (labelStartQ v) x T L (labelPointX v) (labelPointY v) (labelPointZ v) hE p
 have hn:¬LowerActive i:=by unfold LowerActive;omega
 exact ⟨fun k=>(hd k).1 d i hn,fun k=>(hy k).1 d i hn,fun k=>(he k).1 d i hn⟩
#print axioms actualLowerBankDummy
#print axioms actualLowerBankDummy_exponents
end
end AtlasD6SourceLabel