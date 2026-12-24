import D6SourceCoefficientPhysicalLowerTapes
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6Aux
variable {B:Type*}[CommRing B]
def sremNext (a b c d:Fin 81→B)(e:Fin 82→B)(n:Nat)(p:Vector B n):B:=
 (∑ j:Fin (n+1),(coef80 a j.val*coef80 b (n-j.val)-coef80 c j.val*coef80 d (n-j.val))) -
 (∑ j:Fin n,(p[j.val]'j.isLt)*coef81 e (n-j.val))
def sremBank (a b c d:Fin 81→B)(e:Fin 82→B):(n:Nat)→Vector B (n+1)
 | 0=>#v[sremNext a b c d e 0 #v[]]
 | n+1=>let p:=sremBank a b c d e n; p.push (sremNext a b c d e (n+1) p)
theorem sremBank_read (a b c d:Fin 81→B)(e:Fin 82→B)(n i:Nat)(hi:i<n+1):
 (sremBank a b c d e n)[i]'hi=sremReg a b c d e i:=by
 induction n generalizing i with
 | zero=>
   have h:i=0:=by omega
   subst i
   rw [sremReg]
   simp [sremBank,sremNext]
 | succ n ih=>
   by_cases h:i=n+1
   · subst i
     simp only [sremBank,Vector.getElem_push_eq,sremNext]
     rw [sremReg]
     congr 1
     apply Finset.sum_congr rfl
     intro j _
     rw [ih]
   · have h':i<n+1:=by omega
     rw [sremBank,Vector.getElem_push_lt h',ih]
def sremBank80 (a b c d:Fin 81→B)(e:Fin 82→B):Fin 80→B:=
 let p:=sremBank a b c d e 79
 fun j=>p[j.val]'j.isLt
theorem sremBank80_eq (a b c d:Fin 81→B)(e:Fin 82→B):
 sremBank80 a b c d e=fun j=>sremReg a b c d e j.val:=by
 funext j
 exact sremBank_read a b c d e 79 _ _
#print axioms sremBank_read
#print axioms sremBank80_eq
end D6RationalStartupAST


