import RR1296D4B2ActualDpFullNeutral
import D6CleanUniversalBank
namespace RR1296D4B2ActualFullBankNeutral
open D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualCRT AtlasD6UniversalStart AtlasD6UniversalBank
set_option maxHeartbeats 800000
lemma late_roots_neutral (s:Start ℤ)
 (h217:s.raw 217+s.raw 218*s.q=1)(h230:s.raw 230+s.raw 231*s.q=1)(h241:s.raw 241+s.raw 242*s.q=1)(h252:s.raw 252+s.raw 253*s.q=1)
 (h274:ctrEta s.raw+ctrXi s.raw*s.q=1):late s (fun _=>1)=fun _=>1:=by
 funext i;unfold late
 split_ifs
 · exact h217
 · exact h230
 · exact h241
 · exact h252
 · exact h274
 · rfl
lemma root215_neutral (s:Start ℤ)(hDp:dpFull s (fun _=>1)=fun _=>1)
 (h215:s.raw 215*(lead215 (g4 s (fun _=>1))).num+s.raw 216*s.q=1):root215 s (fun _=>1)=fun _=>1:=by
 funext i;unfold root215
 rw [hDp]
 split_ifs;exact h215;rfl
lemma root228_neutral (s:Start ℤ)(hDp:dpFull s (fun _=>1)=fun _=>1)
 (h228:s.raw 228*(proj s (fun _=>1)).num+s.raw 229*s.q=1):root228 s (fun _=>1)=fun _=>1:=by
 funext i;unfold root228
 rw [hDp]
 split_ifs;exact h228;rfl
lemma actual_full_bank_neutral (s:Start ℤ)(hDp:dpFull s (fun _=>1)=fun _=>1)
 (h215:s.raw 215*(lead215 (g4 s (fun _=>1))).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s (fun _=>1)).num+s.raw 229*s.q=1)
 (h230:s.raw 230+s.raw 231*s.q=1)(h241:s.raw 241+s.raw 242*s.q=1)(h252:s.raw 252+s.raw 253*s.q=1)
 (h274:ctrEta s.raw+ctrXi s.raw*s.q=1):AtlasD6UniversalBank.bank s=fun _=>1:=by
 unfold AtlasD6UniversalBank.bank
 rw [late_roots_neutral s h217 h230 h241 h252 h274,root215_neutral s hDp h215,root228_neutral s hDp h228,hDp]
#print axioms actual_full_bank_neutral
end RR1296D4B2ActualFullBankNeutral

