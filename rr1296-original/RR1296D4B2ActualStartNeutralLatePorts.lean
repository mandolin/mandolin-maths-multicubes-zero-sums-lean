import RR1296D4B2ActualLateEPhysicalLocality
import RR1296D4B2ActualFullBankNeutral
namespace RR1296D4B2ActualStartNeutralLatePorts
open D6FormalActualPorts D6PhysicalActualELiteral AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualStageRawLocality RR1296D4B2ActualG4RawLocality RR1296D4B2ActualLateDYUpperPatchInvariant RR1296D4B2ActualLateEPhysicalLocality
set_option maxHeartbeats 1500000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma latePorts_neutral_agree263 (s:Start ℤ)(w:Fin 364→ℤ)(hp:∀k,k.val<263→w k=s.raw k)(hb:AtlasD6UniversalBank.bank {s with raw:=w}=one):
 let t:Start ℤ:={s with raw:=w}
 lateD t=lateDD one s.raw s.q (g4 s one) false ∧
 lateYY t=lateY one s.raw s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one) ∧
 lateEE t=lateE one s.raw s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one) (S4 s one).H (S4 s one).err :=by
 dsimp only
 have HG:=g4_agree207 s w one (fun k hk=>hp k (by omega))
 obtain ⟨A,B,C0⟩:=packs_agree207 s w one (fun k hk=>hp k (by omega))
 have S:=S4_agree215 s w one (fun k hk=>hp k (by omega))
 have G:(stage {s with raw:=w}).G=g4 s one:=by unfold stage;rw [hb,stageG_eq_g4,HG]
 have Hh:(stage {s with raw:=w}).H=(S4 s one).H:=by unfold stage;rw [hb,S]
 have He:(stage {s with raw:=w}).err=(S4 s one).err:=by unfold stage;rw [hb,S]
 unfold lateD lateYY lateEE
 rw [hb,G,A,B,C0,Hh,He]
 obtain ⟨HD,HY⟩:=actual_lateDY_agree263 one s.raw w s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one) hp
 exact ⟨HD,HY,lateE_agree263 one s.raw w s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one) (S4 s one).H (S4 s one).err hp⟩
#print axioms latePorts_neutral_agree263
end RR1296D4B2ActualStartNeutralLatePorts
