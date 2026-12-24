import RR1296D4B2ActualStartPatchBank
import RR1296D4B2ActualStartNeutralLatePorts
import RR1296D4B2ActualStartPreservation
namespace RR1296D4B2ActualStartTerminalGlue
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualCRT D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualFinalPoly AtlasD6ActualIntStart AtlasD6ActualIntegerAllInputs RR1296D4B2ActualStartPatchBank RR1296D4B2ActualStartNeutralLatePorts RR1296D4B2ActualStartPreservation
set_option maxHeartbeats 1000000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma start_terminal_glue (s:Start ℤ)(hS0:mapStart φ s=Qstart s.raw)
 (hDp:dpFull s one=one)
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s one).num+s.raw 229*s.q=1)
 (h230:s.raw 230+s.raw 231*s.q=1)(h241:s.raw 241+s.raw 242*s.q=1)(h252:s.raw 252+s.raw 253*s.q=1)
 (w:Fin 364→ℤ)(hp:∀k,k.val<263→w k=s.raw k)(h274:w 274=1)(h275:w 275=0):
 let t:Start ℤ:={s with raw:=w}
 mapStart φ t=Qstart w ∧ AtlasD6UniversalBank.bank t=one ∧
 out t=outDirect one w (upperDirect one w s.q (lateDD one s.raw s.q (g4 s one) false)
  (lateY one s.raw s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one))
  (lateE one s.raw s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one) (S4 s one).H (S4 s one).err)):=by
 have hc:ctrEta w+ctrXi w*s.q=1:=by simp only [ctrEta,ctrXi,h274,h275,zero_mul,add_zero]
 have hb:=actual_start_neutral_bank_after263 s w hp hDp h215 h217 h228 h230 h241 h252 hc
 obtain ⟨Hd,Hy,He⟩:=latePorts_neutral_agree263 s w hp hb
 have Hs:=Start_update_prefix137 s w hS0 (fun k hk=>hp k (by omega))
 refine ⟨Hs,hb,?_⟩
 try dsimp only
 unfold out
 rw [hb,Hd,Hy,He]
#print axioms start_terminal_glue
end RR1296D4B2ActualStartTerminalGlue
