import RR1296D4B2ActualStartGeometryLate
import RR1296D4B2ActualStartPatchBank
import RR1296D4B2ActualStartPreservation
namespace RR1296D4B2ActualStartLatePreserve
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualIntegerAllInputs RR1296D4B2ActualG4RawLocality RR1296D4B2ActualDpFullRawLocality RR1296D4B2ActualProjRawLocality RR1296D4B2ActualStartPreservation
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_roots_after241 (s:Start ℤ)(w:Fin 364→ℤ)(hp:∀k,k.val<241→w k=s.raw k)
 (hs:mapStart φ s=Qstart s.raw)(hDp:dpFull s one=one)
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s one).num+s.raw 229*s.q=1)(h230:s.raw 230+s.raw 231*s.q=1):
 let t:Start ℤ:={s with raw:=w}
 mapStart φ t=Qstart w ∧ dpFull t one=one ∧
 t.raw 215*(lead215 (g4 t one)).num+t.raw 216*t.q=1 ∧
 t.raw 217+t.raw 218*t.q=1 ∧ t.raw 228*(proj t one).num+t.raw 229*t.q=1 ∧ t.raw 230+t.raw 231*t.q=1:=by
 dsimp only
 have Hs:=Start_update_prefix137 s w hs (fun k hk=>hp k (by omega))
 have HB:=dpFull_agree215 s w one (fun k hk=>hp k (by omega))
 have HG:=g4_agree207 s w one (fun k hk=>hp k (by omega))
 have HP:=proj_agree228 s w one (fun k hk=>hp k (by omega))
 refine ⟨Hs,HB.trans hDp,?_,?_,?_,?_⟩
 · rw [HG,hp 215 (by decide),hp 216 (by decide)];exact h215
 · rw [hp 217 (by decide),hp 218 (by decide)];exact h217
 · rw [HP,hp 228 (by decide),hp 229 (by decide)];exact h228
 · rw [hp 230 (by decide),hp 231 (by decide)];exact h230
#print axioms actual_start_roots_after241
end RR1296D4B2ActualStartLatePreserve
