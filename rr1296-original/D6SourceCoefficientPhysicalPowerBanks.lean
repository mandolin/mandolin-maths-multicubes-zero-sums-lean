import D6SourceCoefficientHybridKaratsuba
import D6SourceCoefficientTraceMomentActualBanks
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasD6RingMap AtlasSixBridge D6ActualJbase D6Tag1DnormActual
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def fastOutputs (f:P→+*B):Vector (B×B) 82:=
 spectralOutputsFromBank (rAST f) (fastSpectrumASTBank f)
theorem fastOutputs_read (f:P→+*B)(j:Fin 82):
 (fastOutputs f)[j.val]'j.isLt=(eAST f j,epAST f j):=by
 unfold fastOutputs
 rw [fastSpectrumASTBank_eq,spectralOutputs_read]
def fastC (f:P→+*B)(e:Vector (B×B) 82):B:=
 AtlasSix.mkC (xAST f) (phiAST f) (AtlasSix.mkZ (aAST f) (tauAST f) (e[1]).1) (ellAST f)
theorem fastC_eq (f:P→+*B):fastC f (fastOutputs f)=cAST f:=by
 unfold fastC cAST zAST
 rw [show (fastOutputs f)[1]'(by decide)=(eAST f 1,epAST f 1) from fastOutputs_read f 1]
def fastPower (f:P→+*B):Vector (Fin 16→Fin 6→B) 82:=
 hybridPowerBank (deltaAST f) (kAST f) 81
def fastScalarPower (f:P→+*B)(e:Vector (B×B) 82):Vector B 82:=
 scalarPowerBank (fastC f e) 81
theorem fastScalarPower_eq (f:P→+*B):
 fastScalarPower f (fastOutputs f)=actualScalarPowerBank f:=by
 unfold fastScalarPower actualScalarPowerBank
 rw [fastC_eq]
def bankE (e:Vector (B×B) 82)(j:Fin 82):B:=(e[j.val]'j.isLt).1
def bankEp (e:Vector (B×B) 82)(j:Fin 82):B:=(e[j.val]'j.isLt).2
theorem bankE_eq (f:P→+*B):bankE (fastOutputs f)=eAST f:=by
 funext j; exact congrArg Prod.fst (fastOutputs_read f j)
theorem bankEp_eq (f:P→+*B):bankEp (fastOutputs f)=epAST f:=by
 funext j; unfold bankEp; rw [fastOutputs_read]
def tapeFromPowerBanks (c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(n:Nat)(hn:n<82)(co:Fin (n+1)→B)(i:Fin 16):WorkSix B:=
 enc (weightedFromBanks n hn co c p i)
theorem tapeFromPowerBanks_eq (f:P→+*B)(n:Nat)(hn:n<82)(co:Fin (n+1)→B):
 tapeFromPowerBanks (fastScalarPower f (fastOutputs f)) (fastPower f) n hn co=tapeAST f n co:=by
 funext i
 unfold tapeFromPowerBanks tapeAST fastPower
 rw [actualHybridPowerBank_eq,fastScalarPower_eq,weightedFromBanks_eq]
def uFromBanks (c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(e:Vector (B×B) 82)(i:Fin 16):Fin 6→B:=
 weightedFromBanks 81 (by decide) (bankE e) c p i
def utFromBanks (c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(e:Vector (B×B) 82)(i:Fin 16):Fin 6→B:=
 weightedFromBanks 81 (by decide) (bankEp e) c p i
theorem uFromBanks_eq (f:P→+*B):uFromBanks (fastScalarPower f (fastOutputs f)) (fastPower f) (fastOutputs f)=uAST f:=by
 funext i
 unfold uFromBanks fastPower
 rw [actualHybridPowerBank_eq,fastScalarPower_eq,bankE_eq,uBank_eq]
theorem utFromBanks_eq (f:P→+*B):utFromBanks (fastScalarPower f (fastOutputs f)) (fastPower f) (fastOutputs f)=utAST f:=by
 funext i
 unfold utFromBanks fastPower
 rw [actualHybridPowerBank_eq,fastScalarPower_eq,bankEp_eq,utBank_eq]
#print axioms fastC_eq
#print axioms tapeFromPowerBanks_eq
#print axioms uFromBanks_eq
#print axioms utFromBanks_eq
end
end D6RationalStartupAST

