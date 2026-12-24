import D6SourceMultiGeneralFoldRawLocality
import RR1296D4B2ActualLateEPhysicalLocality
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6UniversalStart D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6LiteralTapes
open RR1296D4B2ActualLateRawLocality RR1296D4B2ActualLateEPhysicalLocality RR1296D4B2ActualLateDYUpperPatchInvariant
open GammaActualAllFixedNat
local notation "PT" => Port (Fin 364) ℤ
lemma generalZ0_agree263 (d raw w:Fin 364→ℤ)(D:Nat→PT)(R:List PT)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)(h:∀k,k.val<263→w k=raw k):
 Z0General d w D R r a b c=Z0General d raw D R r a b c:=by
 unfold Z0General
 rw [invTape_agree d raw w D R (fun k hk=>h k (by omega))]
lemma generalZ_agree263 (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)(h:∀k,k.val<263→w k=raw k):
 lateZGeneral d w q G r a b c=lateZGeneral d raw q G r a b c:=by
 funext k
 unfold lateZGeneral ZGeneral
 dsimp only
 rw [D0_agree d raw w q G (fun k hk=>h k (by omega)),generalZ0_agree263 d raw w _ _ r a b c h]
 rw [(centers_agree263 d raw w q h).1]
lemma generalEZ_agree263 (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)
 {l m:Nat}(H:Fin l→PT)(err:Fin m→PT)(h:∀k,k.val<263→w k=raw k):
 stageEZGeneral d w q G r a b c H err=stageEZGeneral d raw q G r a b c H err:=by
 have h0:∀k:Fin 364,k.val<241→w k=raw k:=fun k hk=>h k (by omega)
 have ht:tau215 d w G=tau215 d raw G:=by unfold tau215;rw [lowerLead_agree d raw w G h0]
 have hz:zeta217Tape d w q G=zeta217Tape d raw q G:=by
   funext k;unfold zeta217Tape
   split_ifs with hk
   · unfold pair217 lowerD0Center;rw [lowerLead_agree d raw w G h0,h 217 (by decide),h 218 (by decide),h ⟨219+k.val,by omega⟩ (by simp;omega)]
   · rw [ht]
 unfold stageEZGeneral
 dsimp only
 rw [D0_agree d raw w q G h0,invTape_agree d raw w _ _ h0,h 228 (by decide),h 229 (by decide),generalZ0_agree263 d raw w _ _ r a b c h,hz,ht]
 rw [(centers_agree263 d raw w q h).1]
lemma generalLateYE_agree263 (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(p:Bool)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)
 {l m:Nat}(H:Fin l→PT)(err:Fin m→PT)(h:∀k,k.val<263→w k=raw k):
 lateYGeneral d w q G p r a b c=lateYGeneral d raw q G p r a b c ∧
 lateEGeneral d w q G p r a b c H err=lateEGeneral d raw q G p r a b c H err:=by
 have h0:∀k:Fin 364,k.val<241→w k=raw k:=fun k hk=>h k (by omega)
 have ht:tau215 d w G=tau215 d raw G:=by unfold tau215;rw [lowerLead_agree d raw w G h0]
 obtain ⟨hZ,hD,hY⟩:=centers_agree263 d raw w q h
 have hd:=D0_agree d raw w q G h0
 have hh:=h215_agree d raw w G h0
 have hf:lateDf d w q G p=lateDf d raw q G p:=by unfold lateDf;rw [hd,hh]
 have hdd:lateDD d w q G p=lateDD d raw q G p:=by
   unfold lateDD;rw [hd,hh,hD]
 constructor
 · unfold lateYGeneral
   rw [hY,hh,generalZ_agree263 d raw w q G r a b c h]
 · unfold lateEGeneral
   dsimp only
   rw [hd,generalZ_agree263 d raw w q G r a b c h,generalEZ_agree263 d raw w q G r a b c H err h,hh,ht,hf,hdd,hD,hY]
theorem generalLabelLate_agree263 (s:Start ℤ)(w d:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(p:Bool)(h:∀k,k.val<263→w k=s.raw k):
 labelLateD {s with raw:=w} x T L d p=labelLateD s x T L d p ∧
 labelLateY {s with raw:=w} x T L d p=labelLateY s x T L d p ∧
 labelLateE {s with raw:=w} x T L d p=labelLateE s x T L d p:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 have h1:∀k:Fin 364,k.val<215→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨ha,hb,hc⟩:=labelPacks_agree207 s w d x T L h0
 have hf:=generalFold_agree215 s w d x T L h1
 have hg:=generalFoldG_agree215 s w d x T L h1
 unfold labelLateD labelLateY labelLateE
 rw [hg,ha,hb,hc,hf]
 refine ⟨?_,generalLateYE_agree263 d s.raw w s.q (labelFoldG s x T L d) p (labelRank x) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d) _ _ h⟩
 unfold lateDD
 rw [D0_agree d s.raw w s.q _ (fun k hk=>h k (by omega)),h215_agree d s.raw w _ (fun k hk=>h k (by omega)),(centers_agree263 d s.raw w s.q h).2.1]
#print axioms generalLabelLate_agree263
end AtlasD6SourceMultiCRT
