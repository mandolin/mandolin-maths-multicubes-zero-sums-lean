import D6SourceCoefficientNewtonDP
import D6SourceCoefficientStartupCoreAST
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def spectrumASTBank (f:P→+*B):Vector (B×B) 82:=
 D6RationalSpectralAST.newtBank (fun i=>f (C ((i:ℚ)⁻¹))) (rAST f)
 (AtlasPolynomialLift.tr4 (rAST f) (fun j=>(factAST f j).1) (fun j=>(factAST f j).2.1) (fun j=>(factAST f j).2.2)) 81
theorem spectrumASTBank_read (f:P→+*B)(j:Fin 82):
 (spectrumASTBank f)[j.val]'j.isLt=pairAST f j.val:=
 D6RationalSpectralAST.newtBank_read _ _ _ 81 _ _
def spectralOutputsFromBank (r:B)(b:Vector (B×B) 82):
 Vector (B×B) 82:=
 Vector.ofFn fun j=>let p:=b[j.val]; (p.1+r*p.2,p.2)
theorem spectralOutputs_read (f:P→+*B)(j:Fin 82):
 (spectralOutputsFromBank (rAST f) (spectrumASTBank f))[j.val]'j.isLt=(eAST f j,epAST f j):=by
 simp [spectralOutputsFromBank,spectrumASTBank_read,eAST,epAST]
#print axioms spectrumASTBank_read
#print axioms spectralOutputs_read
end
end D6RationalStartupAST

