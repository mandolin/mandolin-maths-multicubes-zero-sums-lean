import RR1296D4B2ActualStartLateDYE
import RR1296D4B2ActualLateDYEUpperInvariant
namespace RR1296D4B2ActualLateEPhysicalLocality
open D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalProjectionZ D6PhysicalComp36 D6LiteralTapes D6LiteralAdjMV RR1296D4B2ActualLateRawLocality RR1296D4B2ActualLateDYUpperPatchInvariant
set_option maxHeartbeats 1500000
abbrev PT:=Port (Fin 364) ℤ
lemma centers_agree263 (d raw w:Fin 364→ℤ)(q:ℤ)(h:∀k,k.val<263→w k=raw k):
 centerZ d w q=centerZ d raw q ∧ centerD d w q=centerD d raw q ∧ centerY d w q=centerY d raw q:=by
 refine ⟨?_,?_,?_⟩
 · funext k z;unfold centerZ;rw [h 230 (by decide),h 231 (by decide),h (at230 k) (by unfold at230;simp;omega)]
 · funext k z;unfold centerD;rw [h 241 (by decide),h 242 (by decide),h (at241 k) (by unfold at241;simp;omega)]
 · funext k z;unfold centerY;rw [h 252 (by decide),h 253 (by decide),h (at252 k) (by unfold at252;simp;omega)]
lemma Ecomplete_agree263 (d raw w:Fin 364→ℤ)(q:ℤ)(D0 Df DD:Nat→PT)(d0:Fin 10→PT)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)
 {l m:Nat}(H:Fin l→PT)(G zeta:Fin 10→PT)(err:Fin m→PT)(t ell eps h j18 j5:PT)(Pe:Fin 7→PT)
 (hp:∀k,k.val<263→w k=raw k):
 EcompleteTape d w q D0 Df DD d0 a b c H G zeta err t ell eps h j18 j5 Pe=EcompleteTape d raw q D0 Df DD d0 a b c H G zeta err t ell eps h j18 j5 Pe:=by
 obtain ⟨hz,hD,hY⟩:=centers_agree263 d raw w q hp
 unfold EcompleteTape; dsimp only
 rw [invTape_agree d raw w D0 _ (fun k hk=>hp k (by omega)),hp 228 (by decide),hp 229 (by decide), Z0_agree d raw w D0 _ a b c (fun k hk=>hp k (by omega)),hz,hD,hY]
lemma lateE_agree263 (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(p:Bool)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT){l m:Nat}(H:Fin l→PT)(err:Fin m→PT)(hp:∀k,k.val<263→w k=raw k):
 lateE d w q G p a b c H err=lateE d raw q G p a b c H err:=by
 have h0:∀k:Fin 364,k.val<241→w k=raw k:=fun k hk=>hp k (by omega)
 have hd:=D0_agree d raw w q G h0
 have hh:=h215_agree d raw w G h0
 have ht:tau215 d w G=tau215 d raw G:=by unfold tau215;rw [lowerLead_agree d raw w G h0]
 have hz:zeta217Tape d w q G=zeta217Tape d raw q G:=by
  funext k;unfold zeta217Tape
  split_ifs with hk
  · unfold pair217 lowerD0Center;rw [lowerLead_agree d raw w G h0,hp 217 (by decide),hp 218 (by decide),hp ⟨219+k.val,by omega⟩ (by simp;omega)]
  · rw [ht]
 have hf:lateDf d w q G p=lateDf d raw q G p:=by unfold lateDf;rw [hd,hh]
 have hD:lateDD d w q G p=lateDD d raw q G p:=(actual_lateDY_agree263 d raw w q G p a b c hp).1
 unfold lateE;rw [hd,hh,ht,hz,hf,hD]
 exact Ecomplete_agree263 d raw w q _ _ _ _ a b c H G _ err _ _ _ _ _ _ _ hp
#print axioms lateE_agree263
end RR1296D4B2ActualLateEPhysicalLocality
