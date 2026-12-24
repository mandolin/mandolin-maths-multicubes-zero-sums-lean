import D6SourceMixedGuardedActualOut
import D6SourceMultiUnguardedActualOut
import D6SourceZeroTagGuard
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6Tag1Ungarded AtlasD6ActualNeutral AtlasD6FinalNormalMap
open GammaActualAllFixedNat
noncomputable section
variable {K:Type*}[Field K][CharZero K] {m:Nat}
theorem mixedOutSourceP_zero (φ:ℚ→+*K)(U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (i0:Fin m)(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (old:∀i (v:Fin 364→ℤ),q v≠0→(∀j,mdActual (z i) (x i) (T i) (L i) v j≠0)→z i=false→LabelOld (x i) (T i) (L i) v φ U Ii W):
 defect (mixedOutSourceP z x T L negate sg wt)=0:=by
 let d:=multiBank (fun i=>mixedLocalBankP (z i) (x i) (T i) (L i) i) pSharedBankP
 apply multiGuardGrid _ multiLocalQP d (multiNeutral (m:=m))
 · intro i
   change multiEv (multiNeutral (m:=m)) (multiLocalQP i)=1
   rw [multiLocalQP_eval,multiNeutral_local,q_neutral]
 · intro j
   change multiEv (multiNeutral (m:=m)) (d j)=1
   cases j with
   | inl p=>
     change multiEv (multiNeutral (m:=m)) (mixedLocalBankP (z p.1) (x p.1) (T p.1) (L p.1) p.1 p.2)=1
     rw [show multiEv (multiNeutral (m:=m)) (mixedLocalBankP (z p.1) (x p.1) (T p.1) (L p.1) p.1 p.2)=
       mdActual (z p.1) (x p.1) (T p.1) (L p.1) (localRawRead (multiNeutral (m:=m)) p.1) p.2 from congrFun (mixedLocalBankP_eval (z p.1) (x p.1) (T p.1) (L p.1) (multiNeutral (m:=m)) p.1) p.2]
     rw [multiNeutral_local]
     cases e:z p.1
     · simpa only [mdActual,mixedBank,e,Bool.false_eq_true,if_false] using labelNeutral_roots (x p.1) (T p.1) (L p.1) p.2
     · simpa only [mdActual,mixedBank,e,if_true] using zeroNeutral_roots p.2
   | inr i=>exact multiNeutral_shared i
 · intro v hq hd
   change multiEv v (defect (mixedOutSourceP z x T L negate sg wt))=0
   rw [defect_map,mixedOutSource_eval]
   have hlq:∀i,q (localRawRead v i)≠0:=by
     intro i
     have h:=hq i
     change multiEv v (multiLocalQP i)≠0 at h
     simpa only [multiLocalQP_eval] using h
   have hld:∀i j,mdActual (z i) (x i) (T i) (L i) (localRawRead v i) j≠0:=by
     intro i j
     have h:=hd (Sum.inl (i,j))
     change multiEv v (mixedLocalBankP (z i) (x i) (T i) (L i) i j)≠0 at h
     rwa [show multiEv v (mixedLocalBankP (z i) (x i) (T i) (L i) i j)=mdActual (z i) (x i) (T i) (L i) (localRawRead v i) j from congrFun (mixedLocalBankP_eval (z i) (x i) (T i) (L i) v i) j] at h
   have hsh:∀i,pShared (fun j=>q (localRawRead v j)) (rawUpperQ v) i≠0:=by
     intro i
     have h:=hd (Sum.inr i)
     change multiEv v (pSharedBankP i)≠0 at h
     rwa [pSharedBank_eval] at h
   exact mixedOutSourceQ_guarded φ U Ii W hu hi hw hw' i0 z x T L negate sg wt v
     (fun i=>(map_ne_zero φ).2 (hlq i)) (fun i j=>(map_ne_zero φ).2 (hld i j))
     (fun i=>(map_ne_zero φ).2 (hsh i)) (fun i e=>old i _ (hlq i) (hld i) e)
theorem mixedOutSourceQ_allRaw (φ:ℚ→+*K)(U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (i0:Fin m)(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (old:∀i (v:Fin 364→ℤ),q v≠0→(∀j,mdActual (z i) (x i) (T i) (L i) v j≠0)→z i=false→LabelOld (x i) (T i) (L i) v φ U Ii W)
 (v:MultiRaw m→ℤ):defect (mixedOutSourceQ z x T L negate sg wt v)=0:=by
 have h:=congrArg (multiEv v) (mixedOutSourceP_zero φ U Ii W hu hi hw hw' i0 z x T L negate sg wt old)
 rw [defect_map,mixedOutSource_eval,map_zero] at h
 exact h
#print axioms mixedOutSourceQ_allRaw
end
end AtlasD6SourceMultiCRT

