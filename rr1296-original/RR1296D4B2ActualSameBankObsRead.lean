import RR1296D4B2ActualObsReadCongr
namespace RR1296D4B2ActualSameBankObsRead
open Polynomial D6Tag1ActualCRT D6FormalActualPorts RR1296D4B2ActualUpperBankReverse RR1296D4B2ActualUpperBankPolynomial RR1296D4B2ActualObsReadCongr RR1296D4B2ActualSourceObsMap GammaActualUpperCRT GammaActualUpperFinalChain GammaUpperProductionCore
variable {K:Type*}[Field K]
lemma same_bank_obs_read (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(q:ℤ)(D Y e:K[X])(hD:D.Monic)(hD9:D.natDegree=9)(g0 a0 Tg Ta:ℤ[X]):
 let w:=patchUpper raw g0 a0 Tg Ta
 let g:=upperG φ w d q D Y
 let f:=g^3-GammaActualUpperPE.Pe (1:K)
 let hf:=actual_f_monic_bank g (actual_g_monic_bank φ w d q D Y hD hD9) (1:K)
 let W:=upperCorr φ w d D Y
 let P:=bankPoly φ d (alphaBank w)
 let T:=bankPoly φ d (alphaTailBank w)
 let a:=P-P%ₘ D+C (φ q)*T
 let e0:=T%ₘ D
 let Ef:=(e+cubeHigh Y W (C (φ q)))%ₘ D
 let R:=sameBankUpper φ d w q 1 D Y e hD hD9
 R.N=slotDet D f Ef a e0 ∧ R.H=obsTopPoly f hf.monic hf.natDegree_eq a 1 ∧ R.S=obsTopPoly f hf.monic hf.natDegree_eq a (1+C 18*X) ∧ R.Z=3*obsTopPoly f hf.monic hf.natDegree_eq a 1*obsTopPoly f hf.monic hf.natDegree_eq a g:=by
 dsimp only
 let w:=patchUpper raw g0 a0 Tg Ta
 let g:=upperG φ w d q D Y
 let f:=g^3-GammaActualUpperPE.Pe (1:K)
 let hf:=actual_f_monic_bank g (actual_g_monic_bank φ w d q D Y hD hD9) (1:K)
 have Hφ:(fun j:Fin f.natDegree=>value φ d (phiBank w (Fin.cast hf.natDegree_eq j)))=topPhi f hf.natDegree_eq:=by
  funext j;rw [patch_bank_phi];exact topPhi_cast_value f hf.natDegree_eq j
 unfold sameBankUpper obsTopPoly
 dsimp only
 rw [Hφ]
 simp [pow_one,map_one,AdjoinRoot.mk_C,f,g,w]
#print axioms same_bank_obs_read
end RR1296D4B2ActualSameBankObsRead


