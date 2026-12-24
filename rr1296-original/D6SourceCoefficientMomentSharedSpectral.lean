import D6SourceCoefficientMomentFactorCache
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B][DecidableEq B]
def traceFromFactorBanks (f:P→+*B)(banks:Fin 4→FactorBanks B):Nat→B×B:=
 let r:=rAST f
 let tr:=freezeFn (fun i:Fin 82=>
  let t0:=(banks 0).trace[i.val]'i.isLt
  let t1:=(banks 1).trace[i.val]'i.isLt
  let t2:=(banks 2).trace[i.val]'i.isLt
  let t3:=(banks 3).trace[i.val]'i.isLt
  AtlasPolynomialLift.pmul r (AtlasPolynomialLift.pmul r (AtlasPolynomialLift.pmul r
    (AtlasPolynomialLift.pmul r (1,0) t0) t1) t2) t3)
 fun n=>if h:n<82 then tr ⟨n,h⟩ else AtlasPolynomialLift.tr4 r (fun j=>(factAST f j).1) (fun j=>(factAST f j).2.1) (fun j=>(factAST f j).2.2) n
theorem traceFromFactorBanks_eq (f:P→+*B):
 traceFromFactorBanks f (sharedFactorBanks f)=
  AtlasPolynomialLift.tr4 (rAST f) (fun j=>(factAST f j).1) (fun j=>(factAST f j).2.1) (fun j=>(factAST f j).2.2):=by
 funext n
 unfold traceFromFactorBanks
 dsimp only
 rw [freezeFn_eq]
 split_ifs with hn
 · simp only [sharedFactorBanks_read,AtlasPolynomialLift.tr4]
   have hh (j:Fin 4):(buildFactorBanks (rAST f) (factAST f j)).trace[n]'hn=AtlasPolynomialLift.trace (rAST f) (factAST f j).1 (factAST f j).2.1 (factAST f j).2.2 n:=buildTrace_read _ _ ⟨n,hn⟩
   rw [hh 0,hh 1,hh 2,hh 3]
 · rfl
def spectralFromFactorBanks (f:P→+*B)(banks:Fin 4→FactorBanks B):Vector (B×B) 82:=
 spectralOutputsFromBank (rAST f) (D6RationalSpectralAST.newtBank (fun i=>f (C ((i:ℚ)⁻¹))) (rAST f)
   (traceFromFactorBanks f banks) 81)
theorem spectralFromFactorBanks_eq (f:P→+*B):
 spectralFromFactorBanks f (sharedFactorBanks f)=fastOutputs f:=by
 unfold spectralFromFactorBanks fastOutputs fastSpectrumASTBank
 dsimp only
 rw [traceFromFactorBanks_eq,D6RationalSpectralAST.trace4BankFn_eq]
def momentFromFactorBanks (f:P→+*B)(banks:Fin 4→FactorBanks B)(j:Fin 4)(n:Nat):B:=
 if h:n<83 then (banks j).moment[n]'h else momAt (rAST f) (fAST f j) n
theorem momentFromFactorBanks_eq (f:P→+*B):
 momentFromFactorBanks f (sharedFactorBanks f) = fun j=>momentBankFn (rAST f) (fAST f j):=by
 funext j n
 rw [momentBankFn_eq]
 unfold momentFromFactorBanks
 split_ifs with h
 · rw [sharedFactorBanks_read,←actualFactKey_eq]
   exact buildMoment_read _ _ ⟨n,h⟩
 · rfl
#print axioms traceFromFactorBanks_eq
#print axioms spectralFromFactorBanks_eq
#print axioms momentFromFactorBanks_eq
end
end D6RationalStartupAST



