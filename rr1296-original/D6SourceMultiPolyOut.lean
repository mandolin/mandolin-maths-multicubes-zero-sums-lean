import D6SourceMultiPolyUpperSources
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
variable {m:Nat}
def multiPeTape {I A:Type*}[CommRing A](negate:Bool):Fin 7→Port I A:=
 let e:=intPhase negate
 ![pConst 0,pConst (e^5:A),pConst (45*(e^4:A)),pConst (1080*(e^3:A)),pConst (14580*(e^2:A)),pConst (104976*(e:A)),pConst 314928]
lemma multiPeTape_map {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B](f:A→+*B)(negate:Bool):
 portMap f∘(multiPeTape negate:Fin 7→Port I A)=multiPeTape negate:=by
 funext j
 fin_cases j <;> simp [multiPeTape,Function.comp_apply,const_map,map_mul,map_pow,map_ofNat,map_intCast]
def multiOutSourceP (x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):MultiPP m×MultiPP m×MultiPP m×MultiPP m×MultiPP m:=
 let d:=multiBank (fun i=>multiLocalBankP (x i) (T i) (L i) i) pSharedBankP
 let r:=rawUpperP (m:=m)
 let D:=fun i=>multiLocalDP (x i) (T i) (L i) i negate
 let Y:=fun i=>multiLocalYP (x i) (T i) (L i) i negate
 let E:=fun i=>multiLocalEP (x i) (T i) (L i) i negate
 let o:=actualCommonUpperDirect (intPhase negate:MultiPP m) sg wt d (pPhi r) multiLocalQP Sum.inr (pEta r) (pXi r) D Y E
   (pG0 r) (pConst∘pGtail r) (multiPeTape negate) (fun i=>pConst∘pAlpha0 r i) (fun i=>pConst∘pAlphaTail r i)
 actualMultiOut d (pNorm r) wt o
def multiOutSourceQ (x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)(v:MultiRaw m→ℤ):ℚ×ℚ×ℚ×ℚ×ℚ:=
 let d0:=fun i=>ldActual (x i) (T i) (L i) (localRawRead v i)
 let s:=fun i=>labelStartQ (localRawRead v i)
 let qv:=fun i=>q (localRawRead v i)
 let r:=rawUpperQ v
 let d:=multiBank d0 (pShared qv r)
 let D:=fun i=>portRelabel (localBankIn i)∘labelLateD (s i) (x i) (T i) (L i) (d0 i) negate
 let Y:=fun i=>portRelabel (localBankIn i)∘labelLateY (s i) (x i) (T i) (L i) (d0 i) negate
 let E:=fun i=>portRelabel (localBankIn i)∘labelLateE (s i) (x i) (T i) (L i) (d0 i) negate
 let o:=actualCommonUpperDirect (intPhase negate:ℚ) sg wt d (pPhi r) qv Sum.inr (pEta r) (pXi r) D Y E
   (pG0 r) (pConst∘pGtail r) (multiPeTape negate) (fun i=>pConst∘pAlpha0 r i) (fun i=>pConst∘pAlphaTail r i)
 actualMultiOut d (pNorm r) wt o
lemma multiBank_eval (x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)(v:MultiRaw m→ℤ):
 multiEv v∘multiBank (fun i=>multiLocalBankP (x i) (T i) (L i) i) pSharedBankP=
 multiBank (fun i=>ldActual (x i) (T i) (L i) (localRawRead v i)) (pShared (fun i=>q (localRawRead v i)) (rawUpperQ v)):=by
 funext j
 cases j with
 | inl a=>exact congrFun (multiLocalBankP_eval (x a.1) (T a.1) (L a.1) v a.1) a.2
 | inr i=>exact pSharedBank_eval v i
theorem multiOutSource_eval (x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)(v:MultiRaw m→ℤ):
 tupleMap (multiEv v) (multiOutSourceP x T L negate sg wt)=multiOutSourceQ x T L negate sg wt v:=by
 have hnorm:multiEv v∘pNorm (rawUpperP (m:=m))=pNorm (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have hphi:multiEv v∘pPhi (rawUpperP (m:=m))=pPhi (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have hq:multiEv v∘multiLocalQP=(fun i=>q (localRawRead v i)):=funext (multiLocalQP_eval v)
 have heta:multiEv v∘pEta (rawUpperP (m:=m))=pEta (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have hxi:multiEv v∘pXi (rawUpperP (m:=m))=pXi (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have hg0:multiEv v∘pG0 (rawUpperP (m:=m))=pG0 (rawUpperQ v):=funext fun k=>rawUpper_eval v _
 have htail:portMap (I:=MultiBank m) (multiEv v)∘(pConst∘pGtail (rawUpperP (m:=m)))=(pConst∘pGtail (rawUpperQ v)):=funext fun k=>congrArg pConst (rawUpper_eval v _)
 have hD:(fun i=>portMap (multiEv v)∘multiLocalDP (x i) (T i) (L i) i negate)=
    (fun i=>portRelabel (localBankIn i)∘labelLateD (labelStartQ (localRawRead v i)) (x i) (T i) (L i) (ldActual (x i) (T i) (L i) (localRawRead v i)) negate):=funext fun i=>multiLocalDP_eval (x i) (T i) (L i) v i negate
 have hY:(fun i=>portMap (multiEv v)∘multiLocalYP (x i) (T i) (L i) i negate)=
    (fun i=>portRelabel (localBankIn i)∘labelLateY (labelStartQ (localRawRead v i)) (x i) (T i) (L i) (ldActual (x i) (T i) (L i) (localRawRead v i)) negate):=funext fun i=>multiLocalYP_eval (x i) (T i) (L i) v i negate
 have hE:(fun i=>portMap (multiEv v)∘multiLocalEP (x i) (T i) (L i) i negate)=
    (fun i=>portRelabel (localBankIn i)∘labelLateE (labelStartQ (localRawRead v i)) (x i) (T i) (L i) (ldActual (x i) (T i) (L i) (localRawRead v i)) negate):=funext fun i=>multiLocalEP_eval (x i) (T i) (L i) v i negate
 have hα:(fun i=>portMap (I:=MultiBank m) (multiEv v)∘(pConst∘pAlpha0 (rawUpperP (m:=m)) i))=(fun i=>pConst∘pAlpha0 (rawUpperQ v) i):=by funext i k;exact congrArg pConst (rawUpper_eval v _)
 have ht:(fun i=>portMap (I:=MultiBank m) (multiEv v)∘(pConst∘pAlphaTail (rawUpperP (m:=m)) i))=(fun i=>pConst∘pAlphaTail (rawUpperQ v) i):=by funext i k;exact congrArg pConst (rawUpper_eval v _)
 unfold multiOutSourceP multiOutSourceQ
 rw [actualMultiOut_map,actualCommonUpperDirect_map,multiBank_eval,multiPeTape_map,map_intCast,hnorm,hphi,hq,heta,hxi,hg0,htail,hD,hY,hE,hα,ht]
#print axioms multiOutSource_eval
end
end AtlasD6SourceMultiCRT
