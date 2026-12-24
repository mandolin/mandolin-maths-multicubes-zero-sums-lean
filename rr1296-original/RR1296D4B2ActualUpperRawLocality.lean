import RR1296D4B2ActualStartLateDYE
namespace RR1296D4B2ActualUpperRawLocality
open D6FormalActualPorts D6Tag1ActualCRT D6Tag1ActualUpperPorts RR1296D4B2ActualStartLateDYE AtlasD6ActualFinalPoly
set_option maxHeartbeats 1200000
abbrev PT:=Port (Fin 364) ℤ
lemma bank_agree360 (raw w:Fin 364→ℤ)(s n:ℕ)(hs:s+n≤364)(hn:s+n≤360)(h:∀k,k.val<360→w k=raw k):
 D6Tag1ActualCRT.bank w s n hs=D6Tag1ActualCRT.bank raw s n hs:=by
 funext k;unfold D6Tag1ActualCRT.bank;rw [h _ (by simp only [Fin.val_mk];have:=k.isLt;omega)]
lemma g0_agree360 (raw w:Fin 364→ℤ)(h:∀k,k.val<360→w k=raw k):g0Bank w=g0Bank raw:=by
 funext k;unfold g0Bank;rw [bank_agree360 raw w 263 11 (by decide) (by decide) h]
lemma upper_banks_agree360 (raw w:Fin 364→ℤ)(h:∀k,k.val<360→w k=raw k):
 gTailBank w=gTailBank raw ∧ alphaBank w=alphaBank raw ∧ alphaTailBank w=alphaTailBank raw ∧ phiBank w=phiBank raw ∧ rhoBank w=rhoBank raw ∧ etaBank w=etaBank raw:=by
 refine ⟨bank_agree360 raw w 276 9 (by decide) (by decide) h,bank_agree360 raw w 285 33 (by decide) (by decide) h,bank_agree360 raw w 318 9 (by decide) (by decide) h,bank_agree360 raw w 327 33 (by decide) (by decide) h,?_,?_⟩
 · simp only [rhoBank,ctrEta,h 274 (by decide)]
 · simp only [etaBank,ctrXi,h 275 (by decide)]
lemma upperDirect_agree360 (d raw w:Fin 364→ℤ)(q:ℤ)(D:Fin 10→PT)(Y E:Fin 9→PT)(h:∀k,k.val<360→w k=raw k):
 upperDirect d w q D Y E=upperDirect d raw q D Y E:=by
 obtain ⟨gT,a,aT,p,r,e⟩:=upper_banks_agree360 raw w h
 have g0:=g0_agree360 raw w h
 have G:physicalG12 d w q D Y=physicalG12 d raw q D Y:=by
  funext k;unfold physicalG12 tag1GTape;rw [g0,gT,r]
 have W:physicalW9 d w D Y=physicalW9 d raw D Y:=by
  funext k;unfold physicalW9 tag1WTape;rw [g0,gT,e]
 have V:physicalV33 d w q D=physicalV33 d raw q D:=by
  funext k;unfold physicalV33 tag1VTape;rw [a,aT]
 unfold upperDirect
 rw [G,W,V,aT]
 unfold physicalUpperTape literalHsw
 rw [p]
#print axioms upperDirect_agree360
end RR1296D4B2ActualUpperRawLocality
