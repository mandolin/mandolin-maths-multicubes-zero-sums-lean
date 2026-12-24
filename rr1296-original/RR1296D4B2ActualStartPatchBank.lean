import RR1296D4B2ActualStartLateDYE
import RR1296D4B2ActualUpperBankReverse
import RR1296D4B2ActualStartProjNeutral
namespace RR1296D4B2ActualStartPatchBank
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualCRT AtlasD6UniversalStart AtlasD6UniversalBank RR1296D4B2ActualG4RawLocality RR1296D4B2ActualProjRawLocality RR1296D4B2ActualDpFullRawLocality RR1296D4B2ActualFullBankNeutral
set_option maxHeartbeats 1400000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_start_neutral_bank_after263 (s:Start ℤ)(w:Fin 364→ℤ)(hp:∀k,k.val<263→w k=s.raw k)
 (hDp:dpFull s one=one)
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s one).num+s.raw 229*s.q=1)
 (h230:s.raw 230+s.raw 231*s.q=1)(h241:s.raw 241+s.raw 242*s.q=1)(h252:s.raw 252+s.raw 253*s.q=1)
 (h274:ctrEta w+ctrXi w*s.q=1):AtlasD6UniversalBank.bank {s with raw:=w}=one:=by
 have Hdp:=dpFull_agree215 s w one (fun k hk=>hp k (by omega))
 have G:=g4_agree207 s w one (fun k hk=>hp k (by omega))
 have P:=proj_agree228 s w one (fun k hk=>hp k (by omega))
 apply actual_full_bank_neutral _
 · exact Hdp.trans hDp
 · change w 215*(lead215 (g4 {s with raw:=w} one)).num+w 216*s.q=1;rw [G,hp 215 (by decide),hp 216 (by decide)];exact h215
 · change w 217+w 218*s.q=1;rw [hp 217 (by decide),hp 218 (by decide)];exact h217
 · change w 228*(proj {s with raw:=w} one).num+w 229*s.q=1;rw [P,hp 228 (by decide),hp 229 (by decide)];exact h228
 · change w 230+w 231*s.q=1;rw [hp 230 (by decide),hp 231 (by decide)];exact h230
 · change w 241+w 242*s.q=1;rw [hp 241 (by decide),hp 242 (by decide)];exact h241
 · change w 252+w 253*s.q=1;rw [hp 252 (by decide),hp 253 (by decide)];exact h252
 · exact h274
#print axioms actual_start_neutral_bank_after263
end RR1296D4B2ActualStartPatchBank
