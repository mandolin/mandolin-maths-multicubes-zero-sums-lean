import RR1296D4B2ActualSameBankObsRead
import D6Tag1SameUpperRead
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
namespace RR1296D4B2ActualUpperSemanticReadback
open RR1296D4B2ActualSameBankObsRead RR1296D4B2ActualObsReadCongr Polynomial D6Tag1ActualCRT D6FormalActualPorts RR1296D4B2ActualUpperBankReverse RR1296D4B2ActualUpperBankPolynomial RR1296D4B2ActualUpperBankRestored RR1296D4B2ActualSourceObsMap RR1296D4B2ActualSlotMap GammaActualUpperCRT GammaActualUpperFinalChain GammaUpperProductionCore RR1296D4B2ActualTopRowExact RR1296D4B2ActualIntegerTopUnit RR1296D4B2ActualTargetInterpolation
variable {K:Type*}[Field K]
lemma Pe_one_eq_target (K:Type*)[CommRing K]:(GammaActualUpperPE.Pe (1:K))=targetP:=by
 simp [GammaActualUpperPE.Pe,targetP,Polynomial.C_ofNat]
lemma actual_upper_semantic_readback (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(q:ℤ)(D Y e g a Tg Ta:ℤ[X])
 (hD:D.Monic)(hD9:D.natDegree=9)(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)(hTg:Tg.natDegree<9)(hTa:Ta.natDegree<9)(hd:d 274=1)
 (hgR:g+(Y-g)%ₘ D+C q*Tg=g)(haR:a-a%ₘ D+C q*Ta=a)
 (f:ℤ[X])(hf:f.Monic)(hf33:f.natDegree=33)(hfEq:f=g^3-targetP):
 let w:=patchUpper raw g a Tg Ta
 let E:ℤ[X]:=(e+cubeHigh Y Tg (C q))%ₘ D
 let R:=sameBankUpper φ d w q 1 (D.map φ) (Y.map φ) (e.map φ) (hD.map φ) (by rw [hD.natDegree_map,hD9])
 let α:=AdjoinRoot.mk f a
 R.N=φ (slotDet D f E a Ta) ∧ R.H=φ (actualThetaInt f hf hf33 α 1) ∧
 R.S=φ (actualThetaInt f hf hf33 α (1+18*AdjoinRoot.root f)) ∧ R.Z=φ (3*actualThetaInt f hf hf33 α 1*actualThetaInt f hf hf33 α (AdjoinRoot.mk f g)) := by
 dsimp only
 obtain ⟨Hg,HW,Ha,He⟩:=exact_upper_bank_restore φ raw d q D Y g a Tg Ta hD hD9 hg hg11 ha hTg hTa hd hgR haR
 let w:=patchUpper raw g a Tg Ta
 let Dq:=D.map φ
 let Yq:=Y.map φ
 let eq:=e.map φ
 let gg:=upperG φ w d q Dq Yq
 let ff:=gg^3-GammaActualUpperPE.Pe (1:K)
 let hh:=actual_f_monic_bank gg (actual_g_monic_bank φ w d q Dq Yq (hD.map φ) (by rw [hD.natDegree_map,hD9])) (1:K)
 have F:ff=f.map φ:=by unfold ff gg w Dq Yq;rw [Hg,Pe_one_eq_target,hfEq,Polynomial.map_sub,Polynomial.map_pow];simp [targetP]
 let P0:=bankPoly φ d (alphaBank w)
 let T0:=bankPoly φ d (alphaTailBank w)
 let aa:=P0-P0%ₘ Dq+C (φ q)*T0
 let E0:=(e+cubeHigh Y Tg (C q))%ₘ D
 have AA:aa=a.map φ:=Ha
 have HE:E0.map φ=(eq+cubeHigh Yq (Tg.map φ) (C (φ q)))%ₘ Dq:=by
  unfold E0 eq Yq Dq cubeHigh; simp [map_modByMonic φ hD,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C]
 have Hs:=same_bank_obs_read φ raw d q Dq Yq eq (hD.map φ) (by rw [hD.natDegree_map,hD9]) g a Tg Ta
 have HN:(sameBankUpper φ d w q 1 Dq Yq eq (hD.map φ) (by rw [hD.natDegree_map,hD9])).N=φ (slotDet D f E0 a Ta):=by
  rw [Hs.1]
  change slotDet Dq ff ((eq+cubeHigh Yq (upperCorr φ w d Dq Yq) (C (φ q)))%ₘ Dq) aa (T0%ₘ Dq)=_
  rw [F,AA,show upperCorr φ w d Dq Yq=Tg.map φ from HW,←HE,show T0%ₘ Dq=Ta.map φ from He]
  exact (actual_slotDet_map φ D f E0 a Ta hD).symm
 have Hfd:(f.map φ).natDegree=33:=(hf.natDegree_map φ).trans hf33
 have H1:obsTopPoly ff hh.monic hh.natDegree_eq aa 1=φ (actualThetaInt f hf hf33 (AdjoinRoot.mk f a) 1):=by
  rw [obsTop_congr ff (f.map φ) aa (a.map φ) 1 (Polynomial.map φ 1) hh.monic (hf.map φ) hh.natDegree_eq Hfd F AA (by simp : (1:K[X])=(1:ℤ[X]).map φ)]
  rw [obsTop_map φ f hf hf33 a 1];simp
 have H2:obsTopPoly ff hh.monic hh.natDegree_eq aa (1+C 18*X)=φ (actualThetaInt f hf hf33 (AdjoinRoot.mk f a) (1+18*AdjoinRoot.root f)):=by
  have H:(1+C 18*X:K[X])=(1+C 18*X:ℤ[X]).map φ:=by simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_one,Polynomial.map_ofNat,map_ofNat,Polynomial.map_X]
  rw [obsTop_congr ff (f.map φ) aa (a.map φ) _ _ hh.monic (hf.map φ) hh.natDegree_eq Hfd F AA H,obsTop_map φ f hf hf33 a (1+C 18*X)]
  simp only [map_add,map_one,map_mul,AdjoinRoot.mk_X,C_ofNat]
  rw [map_ofNat]
 have H3:obsTopPoly ff hh.monic hh.natDegree_eq aa gg=φ (actualThetaInt f hf hf33 (AdjoinRoot.mk f a) (AdjoinRoot.mk f g)):=by
  rw [obsTop_congr ff (f.map φ) aa (a.map φ) gg (g.map φ) hh.monic (hf.map φ) hh.natDegree_eq Hfd F AA Hg,obsTop_map φ f hf hf33 a g]
 refine ⟨HN,?_,?_,?_⟩
 · exact Hs.2.1.trans H1
 · exact Hs.2.2.1.trans H2
 · rw [Hs.2.2.2];change 3*obsTopPoly ff hh.monic hh.natDegree_eq aa 1*obsTopPoly ff hh.monic hh.natDegree_eq aa gg=_
   rw [H1,H3,map_mul,map_mul,map_ofNat]
#print axioms actual_upper_semantic_readback
end RR1296D4B2ActualUpperSemanticReadback








