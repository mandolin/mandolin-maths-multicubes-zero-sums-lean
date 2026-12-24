import D6SourceCoefficientTraceDPBank
import D6SourceCoefficientStartupTapeAST
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def fastSpectrumASTBank (f:P→+*B):Vector (B×B) 82:=
 let r:=rAST f
 let trace:=D6RationalSpectralAST.trace4BankFn r (fun j=>(factAST f j).1) (fun j=>(factAST f j).2.1) (fun j=>(factAST f j).2.2)
 D6RationalSpectralAST.newtBank (fun i=>f (C ((i:ℚ)⁻¹))) r trace 81
theorem fastSpectrumASTBank_eq (f:P→+*B):fastSpectrumASTBank f=spectrumASTBank f:=by
 unfold fastSpectrumASTBank spectrumASTBank
 dsimp only
 rw [D6RationalSpectralAST.trace4BankFn_eq]
def momStep (R:B)(ff:Fact B)(a b c:B):B:=ff.c*c-R*ff.B*b+R*ff.a*a
def momSeq (R:B)(ff:Fact B):Nat→B:=D6RationalSpectralAST.rec3 0 1 ff.c (momStep R ff)
theorem momentState_seq (R:B)(ff:Fact B)(n:Nat):
 momentState R ff n=(momSeq R ff n,momSeq R ff (n+1),momSeq R ff (n+2)):=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [momentState,ih]
   rfl
theorem momAt_seq (R:B)(ff:Fact B)(n:Nat):momAt R ff n=momSeq R ff n:=by
 unfold momAt
 split_ifs with h h'
 · subst n;rfl
 · subst n;rfl
 · rw [momentState_seq]
   change momSeq R ff (n-2+2)=momSeq R ff n
   congr 1
   omega
def momentBank (R:B)(ff:Fact B):Vector B 84:=
 D6RationalSpectralAST.rec3Bank 0 1 ff.c (momStep R ff) 81
theorem momentBank_read (R:B)(ff:Fact B)(n:Fin 84):
 (momentBank R ff)[n.val]'n.isLt=momAt R ff n.val:=by
 unfold momentBank
 rw [D6RationalSpectralAST.rec3Bank_read]
 exact (momAt_seq R ff n.val).symm
def momentBankFn (R:B)(ff:Fact B):Nat→B:=
 let bank:=momentBank R ff
 fun n=>if h:n<84 then bank[n]'h else momAt R ff n
theorem momentBankFn_eq (R:B)(ff:Fact B):momentBankFn R ff=momAt R ff:=by
 funext n
 unfold momentBankFn
 split_ifs with h
 · exact momentBank_read R ff ⟨n,h⟩
 · rfl
def extraFromBanks (e:Vector (B×B) 82)(mom:Fin 4→Nat→B)(sh:Fin 4→Nat)(n:Fin 81):B:=
 ∑ i:Fin (n.val+1), ((-1:B)^i.val*∏ j:Fin 4,mom j (i.val+sh j))*(e[n.val-i.val]'(by omega)).1
theorem extraFromBanks_eq (f:P→+*B)(sh:Fin 4→Nat)(n:Fin 81):
 extraFromBanks (spectralOutputsFromBank (rAST f) (fastSpectrumASTBank f)) (fun j=>momentBankFn (rAST f) (fAST f j)) sh n=
 extraAST f sh n:=by
 unfold extraFromBanks extraAST
 simp_rw [momentBankFn_eq,fastSpectrumASTBank_eq]
 apply Finset.sum_congr rfl
 intro i _
 have h:=spectralOutputs_read f ⟨n.val-i.val,by omega⟩
 rw [show (spectralOutputsFromBank (rAST f) (spectrumASTBank f))[n.val-i.val]'(by omega) = (eAST f ⟨n.val-i.val,by omega⟩,epAST f ⟨n.val-i.val,by omega⟩) from h]
#print axioms fastSpectrumASTBank_eq
#print axioms momentBankFn_eq
#print axioms extraFromBanks_eq
end
end D6RationalStartupAST




