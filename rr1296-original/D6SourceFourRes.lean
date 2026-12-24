import D6SourceFourFold
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualFibreInputs AtlasD6ActualInitialResidual
open D6Tag1ActualUpperPorts D6FormalActualPorts D6Tag1PhysicalOrchestration D6Tag1ActualCRT D6PhysicalActualELiteral D6Tag1ActualBasisPort GammaActualActiveFloor GammaActualLowerTerminal
variable {K:Type*}[Field K][CharZero K]
noncomputable def sourceRes0 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)(hq:φ (q v)≠0):
 residual φ (sourceD base v) (q v) (norm3 GammaActualLowerTerminal.P (pol φ (sourceD base v) (sourceA0 base v).a) (pol φ (sourceD base v) (sourceA0 base v).b) (pol φ (sourceD base v) (sourceA0 base v).c)) (sourceS0 base v):=by
 let B:=sourceB base v
 let d:=sourceD base v
 let up:=actual_u B v
 let ip:=actual_i B v
 let ep:=eUP B v
 let ei:=eIP B v
 let a:=(sourceA0 base v).aa
 have he:=actualErrors φ B v hd
 have h:=sourceStartup_stage_residual φ d hd (.localized up) (.localized ip) (.localized ep) (.localized ei) (q v) a u i w
   (by simpa only [toPort,value_const,d,up,ep,sourceD,sourceB,B,actual_u,eUP] using he.1) (by simpa only [toPort,value_const,d,ip,ei,sourceD,sourceB,B,actual_i,eIP] using he.2) hu hi hw hw' hq
 have hn:=actual_three_packs_norm φ d hd up ip a
 change residual φ d (q v) (norm3 GammaActualLowerTerminal.P (pol φ d (A_pack d up ip a)) (pol φ d (B_pack d up ip a)) (pol φ d (C_pack d up ip a))) (sourceS0 base v)
 rw [hn]
 exact h
noncomputable def sourceLegal0 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0):=
 fibreInputSpecs_legal φ (sourceD base v) (rawQ v) hd (q v) 0 (sourceS0 base v) (sourceA0 base v).a (sourceA0 base v).b (sourceA0 base v).c (sourceF0 base v) (sourceSpec0 φ base v hd)
noncomputable def sourceLegal1 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0):=
 fibreInputSpecs_legal φ (sourceD base v) (rawQ v) hd (q v) 1 (sourceS1 base v) (sourceA0 base v).a (sourceA0 base v).b (sourceA0 base v).c (sourceF1 base v) (sourceSpec1 φ base v hd)
noncomputable def sourceLegal2 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0):=
 fibreInputSpecs_legal φ (sourceD base v) (rawQ v) hd (q v) 2 (sourceS2 base v) (sourceA0 base v).a (sourceA0 base v).b (sourceA0 base v).c (sourceF2 base v) (sourceSpec2 φ base v hd)
noncomputable def sourceLegal3 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0):=
 fibreInputSpecs_legal φ (sourceD base v) (rawQ v) hd (q v) 3 (sourceS3 base v) (sourceA0 base v).a (sourceA0 base v).b (sourceA0 base v).c (sourceF3 base v) (sourceSpec3 φ base v hd)
noncomputable def sourceRes1 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)(hq:φ (q v)≠0):=
 useFibre_preserves φ (sourceD base v) hd (q v) _ (sourceS0 base v) _ (sourceRes0 φ base v hd u i w hu hi hw hw' hq) (sourceLegal0 φ base v hd)
noncomputable def sourceRes2 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)(hq:φ (q v)≠0):=
 useFibre_preserves φ (sourceD base v) hd (q v) _ (sourceS1 base v) _ (sourceRes1 φ base v hd u i w hu hi hw hw' hq) (sourceLegal1 φ base v hd)
noncomputable def sourceRes3 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)(hq:φ (q v)≠0):=
 useFibre_preserves φ (sourceD base v) hd (q v) _ (sourceS2 base v) _ (sourceRes2 φ base v hd u i w hu hi hw hw' hq) (sourceLegal2 φ base v hd)
noncomputable def sourceRes4 (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)(hq:φ (q v)≠0):=
 useFibre_preserves φ (sourceD base v) hd (q v) _ (sourceS3 base v) _ (sourceRes3 φ base v hd u i w hu hi hw hw' hq) (sourceLegal3 φ base v hd)
#print axioms sourceRes4
end AtlasD6SourceCell
