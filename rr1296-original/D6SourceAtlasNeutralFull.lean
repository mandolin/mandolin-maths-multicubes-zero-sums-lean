import D6SourceAtlasNeutralUpperModulus
import D6SourceAtlasNeutralRaw
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6Tag1Ungarded
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined RR1296D4B2GeneralLabelBasisColumns
noncomputable section
variable {K:Type*}[Field K][CharZero K]
attribute [local irreducible] actualCommonUpperDirect actualMultiOut mixedLateD mixedLateY mixedLateE
theorem actualGamma364_v2_neutral_n (φ:ℚ→+*K)(U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
 (basis:zero=false→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=Ii∨b= -Ii)→∀k,OldRows a b x (generalAB (labelRank x)) (fun j=>fixedEval a b (generalBasis (labelRank x) T) j k)):
 (actualGamma364_v2 zero x T L AtlasD6ActualNeutral.neutral).1=1:=by
 let v:=gamma364Raw zero AtlasD6ActualNeutral.neutral
 let z:=fun _:Fin 1=>zero
 let X:=fun _:Fin 1=>x
 let TB:=fun _:Fin 1=>T
 let TL:=fun _:Fin 1=>L
 let d0:=fun i=>mdActual (z i) (X i) (TB i) (TL i) (localRawRead v i)
 let s:=fun i=>labelStartQ (localRawRead v i)
 let qv:=fun i=>q (localRawRead v i)
 let r:=rawUpperQ v
 let d:=multiBank d0 (pShared qv r)
 let D:=fun i=>portRelabel (localBankIn i)∘mixedLateD (s i) (z i) (X i) (TB i) (TL i) (d0 i) false
 let Y:=fun i=>portRelabel (localBankIn i)∘mixedLateY (s i) (z i) (X i) (TB i) (TL i) (d0 i) false
 let E:=fun i=>portRelabel (localBankIn i)∘mixedLateE (s i) (z i) (X i) (TB i) (TL i) (d0 i) false
 have hloc:∀i:Fin 1,localRawRead v i=AtlasD6ActualNeutral.neutral:=by
   intro i
   fin_cases i
   exact neutral_gamma_local zero
 have hd0:∀i j,d0 i j=1:=by
   intro i j
   unfold d0 mdActual z X TB TL
   rw [hloc]
   cases zero
   · exact labelNeutral_roots x T L j
   · exact zeroNeutral_roots j
 have hq:∀i:Fin 1,qv i=1:=by intro i;unfold qv;rw [hloc];exact AtlasD6ActualNeutral.q_neutral
 have hs:∀i:Fin 1,pShared qv r i=1:=by
   intro i
   have he:i=0:=Subsingleton.elim _ _
   subst i
   unfold pShared r v
   rw [neutral_gamma_eta zero,neutral_gamma_xi zero,hq]
   simp
 have hd:∀i,d i=1:=by
   intro i
   cases i with
   | inl a=>exact hd0 a.1 a.2
   | inr i=>exact hs i
 have hq':∀i,φ (q (localRawRead v i))≠0:=by intro i;change φ (qv i)≠0;rw [hq,map_one];exact one_ne_zero
 have hd':∀i j,φ (d0 i j)≠0:=by intro i j;rw [hd0,map_one];exact one_ne_zero
 have old:∀i:Fin 1,z i=false→LabelOld (X i) (TB i) (TL i) (localRawRead v i) φ U Ii W:=by
   intro i hz a b ha hb
   exact general_oldRows_from_basis_columns x T a b
     (value φ (ldActual x T L (localRawRead v i))∘labelAA (labelStartQ (localRawRead v i)) x T L (ldActual x T L (localRawRead v i))) (basis hz a b ha hb)
 have hlow:=mixedLowerRead φ z X TB TL (localRawRead v) (pShared qv r) false U Ii W hu hi hw hw' hd' hq' old
 have hPe:crtTapePoly φ d (multiPeTape false)=GammaActualUpperPE.Pe (φ (intPhase false:ℚ)):=by
   rw [map_intCast]
   exact multiPe_read φ d false
 have hR:∀i,d (Sum.inr i)=pEta r i*qOut qv i+pXi r i*qv i:=by intro i;rfl
 have hY:∀i,((crtTapePoly φ d (Y i))^3-crtTapePoly φ d (multiPeTape false))%ₘcrtTapePoly φ d (D i)=C (φ (qv i))*crtTapePoly φ d (E i):=by
   intro i
   rw [hPe,map_intCast]
   exact hlow.2.2 i
 have hA:crtTapePoly φ d (pConst∘pAlpha0 r 0)=1:=by
   apply crtTapePoly_eq_of_coeffs φ d _ 1 (by simp)
   intro k
   simp only [Function.comp_apply,value_const]
   rw [neutral_gamma_alpha0 zero]
   by_cases hk:k.val=0 <;> simp [hk,Polynomial.coeff_one]
 have hT:crtTapePoly φ d (pConst∘pAlphaTail r 0)=1:=by
   apply crtTapePoly_eq_of_coeffs φ d _ 1 (by simp)
   intro k
   simp only [Function.comp_apply,value_const]
   rw [neutral_gamma_alphaTail zero]
   by_cases hk:k.val=0 <;> simp [hk,Polynomial.coeff_one]
 have hn:=commonUpper_neutral_modulus φ (intPhase false:ℚ) d hd (pPhi r) qv (hq 0) Sum.inr (pEta r) (pXi r) D Y E
    (pG0 r) (pConst∘pGtail r) (multiPeTape false) (fun i=>pConst∘pAlpha0 r i) (fun i=>pConst∘pAlphaTail r i) (pNorm r)
    hPe hR hlow.1 hlow.2.1 hY hA hT
 change (mixedOutSourceQ z X TB TL false (fun _=>false) (fun _=>1) v).1=1 at hn
 unfold actualGamma364_v2 mixedOutActualZ
 change (mixedOutSourceQ z X TB TL false (fun _=>false) (fun _=>1) v).1.num=1
 rw [hn]
 rfl
#print axioms actualGamma364_v2_neutral_n
end
end AtlasD6SourceMultiCRT

