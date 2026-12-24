import RR1296D4B2ActualG4RawLocality
import D6CleanUniversalStage
namespace RR1296D4B2ActualStageRawLocality
open D6FormalActualPorts D6LiteralAdjMV D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualEarlyRawLocality RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualG4RawLocality RR1296D4B2ActualFullCoeffsAgree207
set_option maxHeartbeats 1200000
lemma stageG_eq_g4 (s:Start ℤ)(d:Fin 364→ℤ):(S4 s d).G=g4 s d:=rfl
lemma stage_init_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k):S0 {s with raw:=w} d=S0 s d:=by
 obtain ⟨Hu,Hi,Ha⟩:=all_early_inputs_agree207 s w d h
 obtain ⟨Heu,Hei⟩:=fixed_errors_raw_agree207 s w d h
 have H0:h0 {s with raw:=w} d=h0 s d:=by unfold h0;rw [(startup_ui_agree175 d s.raw w s.q s.b s.bU s.bI (fun k hk=>h k (by omega))).1]
 have HE:E0 {s with raw:=w} d=E0 s d:=by unfold E0;rw [Hu,Hi,Ha,Heu,Hei]
 unfold S0
 rw [H0,g0_agree207 s w d h,HE]
lemma packed_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<207→w k=s.raw k)(j:Fin 4):packed {s with raw:=w} d j=packed s d j:=by
 obtain ⟨Hu,Hi,Ha⟩:=all_early_inputs_agree207 s w d h
 unfold packed
 rw [Hu,Hi]
 change realPackedFibre d w s.q s.pts (u s d) (ii s d) j=realPackedFibre d s.raw s.q s.pts (u s d) (ii s d) j
 unfold realPackedFibre
 rw [fourStage_agree175 d s.raw w s.q s.pts j (fun k hk=>h k (by omega)),actual_realFourCoeffs_agree207 d s.raw w s.q s.pts (u s d) (ii s d) h]
lemma fibreStep_agree215 (d raw w:Fin 364→ℤ)(j:Fin 4){n h l m:ℕ}(st:Stage ℤ h l m)
 (a:Fin 12→Port (Fin 364) ℤ)(b:Fin 10→Port (Fin 364) ℤ)(c:Fin 8→Port (Fin 364) ℤ)(f:RawFibre ℤ n)
 (hp:∀k,k.val<215→w k=raw k):physicalFibreStep d w j st a b c f=physicalFibreStep d raw j st a b c f:=by
 have H1:=hp (supportRead j) (by unfold supportRead;simp;omega)
 have H2:=hp (supportReadNext j) (by unfold supportReadNext;simp;omega)
 unfold physicalFibreStep materializeFibre supportInv supportE actualSupportInv
 rw [H1,H2]
lemma S1_agree215 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<215→w k=s.raw k):S1 {s with raw:=w} d=S1 s d:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨HA,HB,HC⟩:=packs_agree207 s w d h0
 unfold S1
 rw [stage_init_agree207 s w d h0,HA,HB,HC,packed_agree207 s w d h0 0]
 exact fibreStep_agree215 d s.raw w 0 _ _ _ _ _ h
lemma S2_agree215 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<215→w k=s.raw k):S2 {s with raw:=w} d=S2 s d:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨HA,HB,HC⟩:=packs_agree207 s w d h0
 unfold S2
 rw [S1_agree215 s w d h,HA,HB,HC,packed_agree207 s w d h0 1]
 exact fibreStep_agree215 d s.raw w 1 _ _ _ _ _ h
lemma S3_agree215 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<215→w k=s.raw k):S3 {s with raw:=w} d=S3 s d:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨HA,HB,HC⟩:=packs_agree207 s w d h0
 unfold S3
 rw [S2_agree215 s w d h,HA,HB,HC,packed_agree207 s w d h0 2]
 exact fibreStep_agree215 d s.raw w 2 _ _ _ _ _ h
lemma S4_agree215 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<215→w k=s.raw k):S4 {s with raw:=w} d=S4 s d:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨HA,HB,HC⟩:=packs_agree207 s w d h0
 unfold S4
 rw [S3_agree215 s w d h,HA,HB,HC,packed_agree207 s w d h0 3]
 exact fibreStep_agree215 d s.raw w 3 _ _ _ _ _ h
#print axioms stageG_eq_g4
#print axioms S4_agree215
end RR1296D4B2ActualStageRawLocality
