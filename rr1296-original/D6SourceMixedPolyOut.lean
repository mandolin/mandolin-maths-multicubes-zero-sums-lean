import D6SourceMixedPolyLowerSources
import D6SourceMultiPolyOut
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
variable {m:Nat}
def mixedOutSourceP (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):MultiPP m×MultiPP m×MultiPP m×MultiPP m×MultiPP m:=
 let d:=multiBank (fun i=>mixedLocalBankP (z i) (x i) (T i) (L i) i) pSharedBankP
 let r:=rawUpperP (m:=m)
 let D:=fun i=>mixedLocalDP (z i) (x i) (T i) (L i) i negate
 let Y:=fun i=>mixedLocalYP (z i) (x i) (T i) (L i) i negate
 let E:=fun i=>mixedLocalEP (z i) (x i) (T i) (L i) i negate
 let o:=actualCommonUpperDirect (intPhase negate:MultiPP m) sg wt d (pPhi r) multiLocalQP Sum.inr (pEta r) (pXi r) D Y E
   (pG0 r) (pConst∘pGtail r) (multiPeTape negate) (fun i=>pConst∘pAlpha0 r i) (fun i=>pConst∘pAlphaTail r i)
 actualMultiOut d (pNorm r) wt o
def mixedOutSourceQ (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)(v:MultiRaw m→ℤ):ℚ×ℚ×ℚ×ℚ×ℚ:=
 let d0:=fun i=>mdActual (z i) (x i) (T i) (L i) (localRawRead v i)
 let s:=fun i=>labelStartQ (localRawRead v i)
 let qv:=fun i=>q (localRawRead v i)
 let r:=rawUpperQ v
 let d:=multiBank d0 (pShared qv r)
 let D:=fun i=>portRelabel (localBankIn i)∘mixedLateD (s i) (z i) (x i) (T i) (L i) (d0 i) negate
 let Y:=fun i=>portRelabel (localBankIn i)∘mixedLateY (s i) (z i) (x i) (T i) (L i) (d0 i) negate
 let E:=fun i=>portRelabel (localBankIn i)∘mixedLateE (s i) (z i) (x i) (T i) (L i) (d0 i) negate
 let o:=actualCommonUpperDirect (intPhase negate:ℚ) sg wt d (pPhi r) qv Sum.inr (pEta r) (pXi r) D Y E
   (pG0 r) (pConst∘pGtail r) (multiPeTape negate) (fun i=>pConst∘pAlpha0 r i) (fun i=>pConst∘pAlphaTail r i)
 actualMultiOut d (pNorm r) wt o
lemma mixedBank_eval (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)(v:MultiRaw m→ℤ):
 multiEv v∘multiBank (fun i=>mixedLocalBankP (z i) (x i) (T i) (L i) i) pSharedBankP=
 multiBank (fun i=>mdActual (z i) (x i) (T i) (L i) (localRawRead v i)) (pShared (fun i=>q (localRawRead v i)) (rawUpperQ v)):=by
 funext j
 cases j with
 | inl a=>exact congrFun (mixedLocalBankP_eval (z a.1) (x a.1) (T a.1) (L a.1) v a.1) a.2
 | inr i=>exact pSharedBank_eval v i
theorem mixedOutSource_eval (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)(v:MultiRaw m→ℤ):
 tupleMap (multiEv v) (mixedOutSourceP z x T L negate sg wt)=mixedOutSourceQ z x T L negate sg wt v:=by
 have hnorm:multiEv v∘pNorm (rawUpperP (m:=m))=pNorm (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have hphi:multiEv v∘pPhi (rawUpperP (m:=m))=pPhi (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have hq:multiEv v∘multiLocalQP=(fun i=>q (localRawRead v i)):=funext (multiLocalQP_eval v)
 have heta:multiEv v∘pEta (rawUpperP (m:=m))=pEta (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have hxi:multiEv v∘pXi (rawUpperP (m:=m))=pXi (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have hg0:multiEv v∘pG0 (rawUpperP (m:=m))=pG0 (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have htail:portMap (I:=MultiBank m) (multiEv v)∘(pConst∘pGtail (rawUpperP (m:=m)))=(pConst∘pGtail (rawUpperQ v)):=funext fun k=>congrArg pConst (rawUpper_eval v _)
 have hD:(fun i=>portMap (multiEv v)∘mixedLocalDP (z i) (x i) (T i) (L i) i negate)=
    (fun i=>portRelabel (localBankIn i)∘mixedLateD (labelStartQ (localRawRead v i)) (z i) (x i) (T i) (L i) (mdActual (z i) (x i) (T i) (L i) (localRawRead v i)) negate):=funext fun i=>mixedLocalDP_eval (z i) (x i) (T i) (L i) v i negate
 have hY:(fun i=>portMap (multiEv v)∘mixedLocalYP (z i) (x i) (T i) (L i) i negate)=
    (fun i=>portRelabel (localBankIn i)∘mixedLateY (labelStartQ (localRawRead v i)) (z i) (x i) (T i) (L i) (mdActual (z i) (x i) (T i) (L i) (localRawRead v i)) negate):=funext fun i=>mixedLocalYP_eval (z i) (x i) (T i) (L i) v i negate
 have hE:(fun i=>portMap (multiEv v)∘mixedLocalEP (z i) (x i) (T i) (L i) i negate)=
    (fun i=>portRelabel (localBankIn i)∘mixedLateE (labelStartQ (localRawRead v i)) (z i) (x i) (T i) (L i) (mdActual (z i) (x i) (T i) (L i) (localRawRead v i)) negate):=funext fun i=>mixedLocalEP_eval (z i) (x i) (T i) (L i) v i negate
 have hα:(fun i=>portMap (I:=MultiBank m) (multiEv v)∘(pConst∘pAlpha0 (rawUpperP (m:=m)) i))=(fun i=>pConst∘pAlpha0 (rawUpperQ v) i):=by funext i k;exact congrArg pConst (rawUpper_eval v _)
 have ht:(fun i=>portMap (I:=MultiBank m) (multiEv v)∘(pConst∘pAlphaTail (rawUpperP (m:=m)) i))=(fun i=>pConst∘pAlphaTail (rawUpperQ v) i):=by funext i k;exact congrArg pConst (rawUpper_eval v _)
 unfold mixedOutSourceP mixedOutSourceQ
 rw [actualMultiOut_map,actualCommonUpperDirect_map,mixedBank_eval,multiPeTape_map,map_intCast,hnorm,hphi,hq,heta,hxi,hg0,htail,hD,hY,hE,hα,ht]
#print axioms mixedOutSource_eval
end
end AtlasD6SourceMultiCRT

