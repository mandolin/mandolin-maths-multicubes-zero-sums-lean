import RR1296D4B2ActualUpperBankRestored
import D6Tag1SameUpperRead
namespace RR1296D4B2ActualObsReadCongr
open Polynomial Matrix D6Tag1ActualCRT D6FormalActualPorts RR1296D4B2ActualUpperBankReverse RR1296D4B2ActualUpperBankPolynomial RR1296D4B2ActualSourceObsMap GammaUpperProductionCore
variable {K:Type*}[Field K]
lemma topPhi_cast_value (f:K[X])(hd:f.natDegree=33)(j:Fin f.natDegree):
 (Pi.single (32:Fin 33) (1:K):Fin 33→K) (Fin.cast hd j)=topPhi f hd j:=by
 unfold topPhi
 let k:Fin f.natDegree:=⟨32,by omega⟩
 change _=(Pi.single k (1:K):Fin f.natDegree→K) j
 by_cases h:j=k
 · subst j;have H:Fin.cast hd k=(32:Fin 33):=rfl
   rw [H,Pi.single_eq_same,Pi.single_eq_same]
 · have H:Fin.cast hd j≠(32:Fin 33):=fun E=>h (Fin.ext (congrArg (fun x:Fin 33=>x.val) E))
   rw [Pi.single_eq_of_ne H,Pi.single_eq_of_ne h]
noncomputable def obsTopPoly (f:K[X])(hf:f.Monic)(hd:f.natDegree=33)(a g:K[X]):K:=obs f hf (AdjoinRoot.mk f a) (topPhi f hd) (AdjoinRoot.mk f g)
lemma obsTop_congr (f f' a a' g g':K[X])(hf:f.Monic)(hf':f'.Monic)(hd:f.natDegree=33)(hd':f'.natDegree=33)
 (F:f=f')(A:a=a')(G:g=g'):obsTopPoly f hf hd a g=obsTopPoly f' hf' hd' a' g':=by subst f';subst a';subst g';rfl
lemma obsTop_map (φ:ℤ→+*K)(f:ℤ[X])(hf:f.Monic)(hd:f.natDegree=33)(a g:ℤ[X]):
 obsTopPoly (f.map φ) (hf.map φ) (by rw [hf.natDegree_map,hd]) (a.map φ) (g.map φ)=φ (RR1296D4B2ActualTopRowExact.actualThetaInt f hf hd (AdjoinRoot.mk f a) (AdjoinRoot.mk f g)):=
 (actual_obs_map φ f hf hd a g).symm
#print axioms topPhi_cast_value
#print axioms obsTop_congr
#print axioms obsTop_map
end RR1296D4B2ActualObsReadCongr

