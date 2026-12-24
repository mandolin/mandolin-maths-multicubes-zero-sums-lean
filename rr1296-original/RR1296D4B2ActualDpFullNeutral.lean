import RR1296D4B2ActualSupportSameRaw
namespace RR1296D4B2ActualDpFullNeutral
open D6FormalActualPorts AtlasD6UniversalStart RR1296D4B2ActualSupportSameRaw
set_option maxHeartbeats 600000
lemma allSupport_neutral (s:Start ℤ)(hb:dbank s (fun _=>1)=fun _=>1)
 (H:∀j:Fin 4,s.raw (supportRead j)*(sup s j (fun _=>1)).num+s.raw (supportReadNext j)*s.q=1):
 allSupport s (fun _=>1)=fun _=>1:=by
 have H0:s.raw 207*(sup s 0 (fun _=>1)).num+s.raw 208*s.q=1:=H 0
 have H1:s.raw 209*(sup s 1 (fun _=>1)).num+s.raw 210*s.q=1:=H 1
 have H2:s.raw 211*(sup s 2 (fun _=>1)).num+s.raw 212*s.q=1:=H 2
 have H3:s.raw 213*(sup s 3 (fun _=>1)).num+s.raw 214*s.q=1:=H 3
 funext i
 unfold allSupport
 rw [hb]
 split_ifs
 · exact H0
 · exact H1
 · exact H2
 · exact H3
 · rfl
lemma dpFull_neutral (s:Start ℤ)(hb:dbank s (fun _=>1)=fun _=>1)
 (H:∀j:Fin 4,s.raw (supportRead j)*(sup s j (fun _=>1)).num+s.raw (supportReadNext j)*s.q=1):
 dpFull s (fun _=>1)=fun _=>1:=by unfold dpFull;rw [allSupport_neutral s hb H,hb]
lemma same_raw_dpFull (s:Start ℤ)(q:ℕ)[Fact q.Prime](hq:s.q=q)
 (hb:dbank s (fun _=>1)=fun _=>1)
 (hu:∀j:Fin 4,((sup s j (fun _=>1)).num:ZMod q)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<207→w k=s.raw k) ∧ dpFull {s with raw:=w} (fun _=>1)=(fun _=>1):=by
 obtain ⟨w,hp,HD,H⟩:=same_raw_four_support_neutral s q hq hb hu
 refine ⟨w,hp,dpFull_neutral _ HD ?_⟩
 intro j
 change w (supportRead j)*(sup {s with raw:=w} j (fun _=>1)).num+w (supportReadNext j)*s.q=1
 exact (congrArg (fun z:ℤ=>w (supportRead j)*(sup {s with raw:=w} j (fun _=>1)).num+w (supportReadNext j)*z=1) hq).mpr (H j)
#print axioms same_raw_dpFull
end RR1296D4B2ActualDpFullNeutral

