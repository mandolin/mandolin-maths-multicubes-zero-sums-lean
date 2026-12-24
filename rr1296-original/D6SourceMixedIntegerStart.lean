import D6SourceMixedUnguardedActualOut
import D6SourceMultiIntegerStart
import D6SourceGeneralLabelWeightedGamma
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6UniversalStart AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
variable {m:Nat} {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
def mixedOutFromStarts (s:Fin m→Start A)(r:Fin (57+44*m)→A)(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):A×A×A×A×A:=
 let d0:=fun i=>mixedBank (s i) (z i) (x i) (T i) (L i)
 let qv:=fun i=>(s i).q
 let d:=multiBank d0 (pShared qv r)
 let D:=fun i=>portRelabel (localBankIn i)∘mixedLateD (s i) (z i) (x i) (T i) (L i) (d0 i) negate
 let Y:=fun i=>portRelabel (localBankIn i)∘mixedLateY (s i) (z i) (x i) (T i) (L i) (d0 i) negate
 let E:=fun i=>portRelabel (localBankIn i)∘mixedLateE (s i) (z i) (x i) (T i) (L i) (d0 i) negate
 let o:=actualCommonUpperDirect (intPhase negate:A) sg wt d (pPhi r) qv Sum.inr (pEta r) (pXi r) D Y E
   (pG0 r) (pConst∘pGtail r) (multiPeTape negate) (fun i=>pConst∘pAlpha0 r i) (fun i=>pConst∘pAlphaTail r i)
 actualMultiOut d (pNorm r) wt o
theorem mixedOutFromStarts_map (f:A→+*B)(hf:ScalarReflect f)(s:Fin m→Start A)(r:Fin (57+44*m)→A)
 (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):
 tupleMap f (mixedOutFromStarts s r z x T L negate sg wt)=mixedOutFromStarts (mapStart f∘s) (f∘r) z x T L negate sg wt:=by
 unfold mixedOutFromStarts
 rw [actualMultiOut_map,actualCommonUpperDirect_map,multiPeTape_map,map_intCast]
 have hd: f∘multiBank (fun i=>mixedBank (s i) (z i) (x i) (T i) (L i)) (pShared (fun i=>(s i).q) r)=
   multiBank (fun i=>mixedBank (mapStart f (s i)) (z i) (x i) (T i) (L i)) (pShared (fun i=>(mapStart f (s i)).q) (f∘r)):=by
   funext j
   cases j with
   | inl a=>exact congrFun (mixedBank_map (s a.1) (z a.1) (x a.1) (T a.1) (L a.1) f hf) a.2
   | inr i=>
     change f (pShared (fun i=>(s i).q) r i)=pShared (fun i=>(mapStart f (s i)).q) (f∘r) i
     simp [pShared,pEta,pXi,map_add,map_mul,qOut_map,mapStart,Function.comp_def]
 rw [hd]
 congr 2
 all_goals first | rfl |
  (funext i k; simp only [Function.comp_apply,portRelabel_map_comm];
   congr 1; have h:=mixedLateD_map (s i) (z i) (x i) (T i) (L i) f hf (mixedBank (s i) (z i) (x i) (T i) (L i)) negate;rw [mixedBank_map (s i) (z i) (x i) (T i) (L i) f hf] at h;exact congrFun h k) |
  (funext i k; simp only [Function.comp_apply,portRelabel_map_comm];
   congr 1; have h:=mixedLateY_map (s i) (z i) (x i) (T i) (L i) f hf (mixedBank (s i) (z i) (x i) (T i) (L i)) negate;rw [mixedBank_map (s i) (z i) (x i) (T i) (L i) f hf] at h;exact congrFun h k) |
  (funext i k; simp only [Function.comp_apply,portRelabel_map_comm];
   congr 1; have h:=mixedLateE_map (s i) (z i) (x i) (T i) (L i) f hf (mixedBank (s i) (z i) (x i) (T i) (L i)) negate;rw [mixedBank_map (s i) (z i) (x i) (T i) (L i) f hf] at h;exact congrFun h k)
#print axioms mixedOutFromStarts_map
end
end AtlasD6SourceMultiCRT

