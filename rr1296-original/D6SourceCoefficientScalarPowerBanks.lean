import D6SourceCoefficientActualStartupASTAll22
import D6SourceCoefficientSpectralBankActualAST
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasD6RingMap
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def scalarPowerBank (c:B):(n:Nat)→Vector B (n+1)
 | 0=>#v[1]
 | n+1=>let b:=scalarPowerBank c n; b.push (b[n]'(by omega)*c)
theorem scalarPowerBank_read (c:B)(n i:Nat)(h:i<n+1):
 (scalarPowerBank c n)[i]'h=c^i:=by
 induction n generalizing i with
 | zero=>
   have hi:i=0:=by omega
   subst i;simp [scalarPowerBank]
 | succ n ih=>
   by_cases hi:i=n+1
   · subst i
     rw [scalarPowerBank,Vector.getElem_push_eq,ih,pow_succ]
   · have hh:i<n+1:=by omega
     rw [scalarPowerBank,Vector.getElem_push_lt hh,ih]
def powerTapeBank (mul6:(Fin 6→B)→(Fin 6→B)→(Fin 6→B))(ds:Nat→B)(K:Fin 16→Fin 6→B):
 (n:Nat)→Vector (Fin 16→Fin 6→B) (n+1)
 | 0=>#v[AtlasXorPower.unitTape]
 | n+1=>let b:=powerTapeBank mul6 ds K n; b.push (AtlasXorPower.dmul mul6 ds (b[n]'(by omega)) K)
theorem powerTapeBank_read (mul6:(Fin 6→B)→(Fin 6→B)→(Fin 6→B))(ds:Nat→B)(K:Fin 16→Fin 6→B)(n i:Nat)(h:i<n+1):
 (powerTapeBank mul6 ds K n)[i]'h=AtlasXorPower.powerTape mul6 ds K i:=by
 induction n generalizing i with
 | zero=>
   have hi:i=0:=by omega
   subst i;simp [powerTapeBank,AtlasXorPower.powerTape]
 | succ n ih=>
   by_cases hi:i=n+1
   · subst i
     rw [powerTapeBank,Vector.getElem_push_eq,ih,AtlasXorPower.powerTape]
   · have hh:i<n+1:=by omega
     rw [powerTapeBank,Vector.getElem_push_lt hh,ih]
def actualPowerBank (f:P→+*B):Vector (Fin 16→Fin 6→B) 82:=powerTapeBank AtlasSix.mul (dsAST f) (kAST f) 81
def actualScalarPowerBank (f:P→+*B):Vector B 82:=scalarPowerBank (cAST f) 81
def weightedFromBanks (n:Nat)(hn:n<82)(co:Fin (n+1)→B)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(m:Fin 16):Fin 6→B:=
 ∑ i:Fin (n+1),(co i*c[n-i.val]'(by omega)) • (p[i.val]'(by have:=i.isLt;omega)) m
theorem weightedFromBanks_eq (f:P→+*B)(n:Nat)(hn:n<82)(co:Fin (n+1)→B)(m:Fin 16):
 weightedFromBanks n hn co (actualScalarPowerBank f) (actualPowerBank f) m=weightedAST f n co m:=by
 unfold weightedFromBanks weightedAST actualScalarPowerBank actualPowerBank
 apply Finset.sum_congr rfl
 intro i _
 rw [scalarPowerBank_read,powerTapeBank_read]
theorem uBank_eq (f:P→+*B)(m:Fin 16):
 weightedFromBanks 81 (by decide) (eAST f) (actualScalarPowerBank f) (actualPowerBank f) m=uAST f m:=by
 rw [weightedFromBanks_eq]
 funext k
 simp [weightedAST,uAST,AtlasStartupEval.ev,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,powersAST]
theorem utBank_eq (f:P→+*B)(m:Fin 16):
 weightedFromBanks 81 (by decide) (epAST f) (actualScalarPowerBank f) (actualPowerBank f) m=utAST f m:=by
 rw [weightedFromBanks_eq]
 funext k
 simp [weightedAST,utAST,AtlasStartupEval.ev,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,powersAST]
#print axioms scalarPowerBank_read
#print axioms powerTapeBank_read
#print axioms weightedFromBanks_eq
#print axioms uBank_eq
#print axioms utBank_eq
end
end D6RationalStartupAST

