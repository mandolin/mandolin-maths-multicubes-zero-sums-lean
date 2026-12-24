import RR1296D4B2ActualStartupRawLocality
import RR1296D4B2ActualSupportNeutralPatch
namespace RR1296D4B2ActualSupportSameRaw
open D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalH0Exact D6LiteralAdjMV AtlasD6UniversalStart RR1296D4B2ActualEarlyRawLocality RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualSupportNeutralPatch
set_option maxHeartbeats 600000
lemma sup_agree175 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<175→w k=s.raw k)(j:Fin 4):
 sup {s with raw:=w} j d=sup s j d:=by
 have HD:dX {s with raw:=w} d=dX s d:=by unfold dX;exact (fourStageDZV_agree175 d s.raw w s.q s.pts h).1
 have HU:= (startup_ui_agree175 d s.raw w s.q s.b s.bU s.bI h).1
 have H0:h0 {s with raw:=w} d=h0 s d:=by unfold h0;rw [HU]
 have H1:h1 {s with raw:=w} d=h1 s d:=by unfold h1;rw [H0,HD]
 have H2:h2 {s with raw:=w} d=h2 s d:=by unfold h2;rw [H1,HD]
 have H3:h3 {s with raw:=w} d=h3 s d:=by unfold h3;rw [H2,HD]
 unfold sup; rw [HD,H0,H1,H2,H3]
lemma same_raw_four_support_neutral (s:Start ℤ)(q:ℕ)[Fact q.Prime](hq:s.q=q)
 (hb:dbank s (fun _=>1)=fun _=>1)
 (hu:∀j:Fin 4,((sup s j (fun _=>1)).num:ZMod q)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<207→w k=s.raw k) ∧
 dbank {s with raw:=w} (fun _=>1)=(fun _=>1) ∧
 ∀j:Fin 4,w (supportRead j)*(sup {s with raw:=w} j (fun _=>1)).num+w (supportReadNext j)*(q:ℤ)=1:=by
 obtain ⟨w,hp,H⟩:=physical_support_neutral_four s.raw q (fun j=>sup s j (fun _=>1)) hu
 refine ⟨w,hp,?_,?_⟩
 · rw [dbank_agree207 s w _ hp,hb]
 · intro j;rw [sup_agree175 s w _ (fun k hk=>hp k (by omega)) j];exact H j
#print axioms sup_agree175
#print axioms same_raw_four_support_neutral
end RR1296D4B2ActualSupportSameRaw
