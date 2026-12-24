import D6SourceZeroEarlyLateLocal
import D6SourceActualBankDummy
import D6SourceMultiGeneralLateRawLocality
set_option linter.all false
namespace AtlasD6ZeroEarly
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6PortLocality AtlasD6ActualLowerSession AtlasD6UniversalStart AtlasD6UniversalBank GammaActualAllFixedNat D6FormalActualPorts
noncomputable section
theorem zeroActualLowerBankDummy (v:Fin 364→ℤ)(p:Bool)(d e:Fin 364→ℚ)(h:∀k,ZeroLowerActive k→d k=e k):
 zeroLateD (labelStartQ v) d p=zeroLateD (labelStartQ v) e p ∧
 zeroLateY (labelStartQ v) d p=zeroLateY (labelStartQ v) e p ∧
 zeroLateE (labelStartQ v) d p=zeroLateE (labelStartQ v) e p:=by
 have hX:∀j,DenSupport ZeroEarly ((labelStartQ v).pts.x j):=fun j=>by change DenSupport ZeroEarly ((P v).x j);rw [px v j];exact den_const _ _
 have hY:∀j,DenSupport ZeroEarly ((labelStartQ v).pts.y j):=fun j=>by change DenSupport ZeroEarly ((P v).y j);rw [py v j];exact den_const _ _
 have hZ:∀j,DenSupport ZeroEarly ((labelStartQ v).pts.z j):=fun j=>by change DenSupport ZeroEarly ((P v).z j);rw [pz v j];exact den_const _ _
 have hE:∀j,DenSupport ZeroEarly ((labelStartQ v).pts.E j):=fun j=>by change DenSupport ZeroEarly ((P v).E j);rw [pe v j];exact den_const _ _
 obtain ⟨hd,hy,he⟩:=zeroLate_local_bank (labelStartQ v) hX hY hZ hE p
 exact ⟨funext fun k=>(hd k).2 d e h,funext fun k=>(hy k).2 d e h,funext fun k=>(he k).2 d e h⟩
theorem zeroActualLowerBankDummy_exponents (v:Fin 364→ℤ)(p:Bool)(d:Fin 364→ℚ)(i:Fin 364)(hi : ¬ZeroLowerActive i):
 (∀k,(zeroLateD (labelStartQ v) d p k).den i=0) ∧
 (∀k,(zeroLateY (labelStartQ v) d p k).den i=0) ∧
 (∀k,(zeroLateE (labelStartQ v) d p k).den i=0):=by
 have hX:∀j,DenSupport ZeroEarly ((labelStartQ v).pts.x j):=fun j=>by change DenSupport ZeroEarly ((P v).x j);rw [px v j];exact den_const _ _
 have hY:∀j,DenSupport ZeroEarly ((labelStartQ v).pts.y j):=fun j=>by change DenSupport ZeroEarly ((P v).y j);rw [py v j];exact den_const _ _
 have hZ:∀j,DenSupport ZeroEarly ((labelStartQ v).pts.z j):=fun j=>by change DenSupport ZeroEarly ((P v).z j);rw [pz v j];exact den_const _ _
 have hE:∀j,DenSupport ZeroEarly ((labelStartQ v).pts.E j):=fun j=>by change DenSupport ZeroEarly ((P v).E j);rw [pe v j];exact den_const _ _
 obtain ⟨hd,hy,he⟩:=zeroLate_local_bank (labelStartQ v) hX hY hZ hE p
 have hn:=hi
 exact ⟨fun k=>(hd k).1 d i hn,fun k=>(hy k).1 d i hn,fun k=>(he k).1 d i hn⟩
#print axioms zeroActualLowerBankDummy
#print axioms zeroActualLowerBankDummy_exponents
end
end AtlasD6ZeroEarly
