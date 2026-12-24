import D6SourceMultiPolyOut
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6Tag1Ungarded
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
variable {K:Type*}[Field K][CharZero K] {m:Nat}
attribute [local irreducible] actualCommonUpper actualCommonUpperDirect actualMultiUpperTape actualNormalize GammaActualRawAST.clearData labelLateD labelLateY labelLateE labelBank
theorem multiOutSourceQ_guarded (φ:ℚ→+*K)(U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (i0:Fin m)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)(v:MultiRaw m→ℤ)
 (hq:∀i,φ (q (localRawRead v i))≠0)
 (hd:∀i j,φ (ldActual (x i) (T i) (L i) (localRawRead v i) j)≠0)
 (hshared:∀i,φ (pShared (fun j=>q (localRawRead v j)) (rawUpperQ v) i)≠0)
 (old:∀i,LabelOld (x i) (T i) (L i) (localRawRead v i) φ U Ii W):
 defect (multiOutSourceQ x T L negate sg wt v)=0:=by
 let d0:=fun i=>ldActual (x i) (T i) (L i) (localRawRead v i)
 let s:=fun i=>labelStartQ (localRawRead v i)
 let qv:=fun i=>q (localRawRead v i)
 let r:=rawUpperQ v
 let d:=multiBank d0 (pShared qv r)
 let D:=fun i=>portRelabel (localBankIn i)∘labelLateD (s i) (x i) (T i) (L i) (d0 i) negate
 let Y:=fun i=>portRelabel (localBankIn i)∘labelLateY (s i) (x i) (T i) (L i) (d0 i) negate
 let E:=fun i=>portRelabel (localBankIn i)∘labelLateE (s i) (x i) (T i) (L i) (d0 i) negate
 have hb:∀j,φ (d j)≠0:=multiBank_nonzero φ d0 (pShared qv r) hd hshared
 have hh:=multiGeneralLowerRead φ x T L (localRawRead v) (pShared qv r) negate U Ii W hu hi hw hw' hd hq old
 have hPe:crtTapePoly φ d (multiPeTape negate)=GammaActualUpperPE.Pe (φ (intPhase negate:ℚ)):=by
   rw [map_intCast]
   exact multiPe_read φ d negate
 have heps:(φ (intPhase negate:ℚ))^6=1:=by rw [map_intCast];cases negate <;> norm_num [intPhase]
 have hR:∀i,d (Sum.inr i)=pEta r i*qOut qv i+pXi r i*qv i:=by intro i;rfl
 have hY:∀i,((crtTapePoly φ d (Y i))^3-crtTapePoly φ d (multiPeTape negate))%ₘcrtTapePoly φ d (D i)=C (φ (qv i))*crtTapePoly φ d (E i):=by
   intro i
   rw [hPe,map_intCast]
   exact hh.2.2 i
 have h:=actualCommonUpper_clear (intPhase negate:ℚ) i0 sg wt φ φ.injective d (pPhi r) hb qv Sum.inr (pEta r) (pXi r) D Y E
   (pG0 r) (pConst∘pGtail r) (multiPeTape negate) (fun i=>pConst∘pAlpha0 r i) (fun i=>pConst∘pAlphaTail r i) (pNorm r)
   hPe hR hh.1 hh.2.1 hY heps
 rw [actualCommonUpperDirect_eq] at h
 unfold multiOutSourceQ defect actualMultiOut
 exact sub_eq_zero.mpr h.2
#print axioms multiOutSourceQ_guarded
end
end AtlasD6SourceMultiCRT
