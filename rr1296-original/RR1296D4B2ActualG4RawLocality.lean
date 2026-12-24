import RR1296D4B2ActualFullCoeffsAgree207
import RR1296D4B2ActualStartupRawLocality
import D6CleanUniversalBank
namespace RR1296D4B2ActualG4RawLocality
open D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalH0Exact AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6StartupErrorPorts RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualEarlyRawLocality RR1296D4B2ActualFullCoeffsAgree207
set_option maxHeartbeats 1500000
lemma fixed_errors_raw_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k):eu {s with raw:=w} d=eu s d ∧ ei {s with raw:=w} d=ei s d:=by
 simp [eu,ei,euPort,eiPort,fixedLead137,h 137 (by decide),h 138 (by decide),h 139 (by decide),h 140 (by decide),h 141 (by decide),h 142 (by decide)]
lemma all_early_inputs_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k):
 u {s with raw:=w} d=u s d ∧ ii {s with raw:=w} d=ii s d ∧ aa {s with raw:=w} d=aa s d:=by
 obtain ⟨Hu,Hi⟩:=startup_ui_agree175 d s.raw w s.q s.b s.bU s.bI (fun k hk=>h k (by omega))
 have Hu':u {s with raw:=w} d=u s d:=Hu
 have Hi':ii {s with raw:=w} d=ii s d:=Hi
 refine ⟨Hu',Hi',?_⟩
 unfold aa
 rw [Hu',Hi']
 exact congrArg RealFourCoeffs.aa (actual_realFourCoeffs_agree207 d s.raw w s.q s.pts (u s d) (ii s d) h)
lemma g0_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k):g0 {s with raw:=w} d=g0 s d:=by
 obtain ⟨Hu,Hi,Ha⟩:=all_early_inputs_agree207 s w d h
 obtain ⟨Heu,Hei⟩:=fixed_errors_raw_agree207 s w d h
 unfold g0
 rw [Hu,Hi,Ha,Heu,Hei]
lemma dX_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k):dX {s with raw:=w} d=dX s d:=by
 unfold dX
 exact (fourStageDZV_agree175 d s.raw w s.q s.pts (fun k hk=>h k (by omega))).1
lemma g4_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k):g4 {s with raw:=w} d=g4 s d:=by
 unfold g4 g3 g2 g1
 rw [dX_agree207 s w d h,g0_agree207 s w d h]
lemma packs_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k):aPack {s with raw:=w} d=aPack s d ∧ bPack {s with raw:=w} d=bPack s d ∧ cPack {s with raw:=w} d=cPack s d:=by
 obtain ⟨Hu,Hi,Ha⟩:=all_early_inputs_agree207 s w d h
 simp only [aPack,bPack,cPack,Hu,Hi,Ha,and_self]
#print axioms g4_agree207
#print axioms packs_agree207
end RR1296D4B2ActualG4RawLocality

