import D6SourceCoefficientSpectralRingAST
set_option linter.all false
namespace D6RationalSpectralAST
variable {A:Type*}[CommRing A]
def newtNext (v:Nat→A)(r:A)(tr:Nat→A×A)(n:Nat)(b:Vector (A×A) n):A×A:=
 ((∑ j:Fin n,(b[n-(j.val+1)]'(by omega)).1*(tr (j.val+1)).1*(-1:A)^j.val)*v n,
 (∑ j:Fin n,(AtlasPolynomialLift.pmul r (b[n-(j.val+1)]'(by omega)) (tr (j.val+1))).2*(-1:A)^j.val)*v n)
def newtBank (v:Nat→A)(r:A)(tr:Nat→A×A):(n:Nat)→Vector (A×A) (n+1)
 | 0=>#v[(1,0)]
 | n+1=>let b:=newtBank v r tr n;b.push (newtNext v r tr (n+1) b)
theorem newtBank_read (v:Nat→A)(r:A)(tr:Nat→A×A)(n i:Nat)(hi:i<n+1):
 (newtBank v r tr n)[i]'hi=AtlasPolynomialLift.newt v r tr i:=by
 induction n generalizing i with
 | zero=>
   have h:i=0:=by omega
   subst i
   simp [newtBank,AtlasPolynomialLift.newt]
 | succ n ih=>
   by_cases h:i=n+1
   · subst i
     simp only [newtBank,Vector.getElem_push_eq,newtNext]
     rw [AtlasPolynomialLift.newt]
     simp only [Nat.succ_ne_zero,↓reduceDIte]
     congr 1
     · congr 1
       apply Finset.sum_congr rfl
       intro j _
       rw [ih]
     · congr 1
       apply Finset.sum_congr rfl
       intro j _
       rw [ih]
   · have h':i<n+1:=by omega
     simp only [newtBank,Vector.getElem_push_lt h']
     exact ih i h'
def newtFast (v:Nat→A)(r:A)(tr:Nat→A×A)(n:Nat):A×A:=
 (newtBank v r tr n)[n]'(by omega)
theorem newtFast_eq (v:Nat→A)(r:A)(tr:Nat→A×A)(n:Nat):
 newtFast v r tr n=AtlasPolynomialLift.newt v r tr n:=newtBank_read v r tr n n _
#print axioms newtBank_read
#print axioms newtFast_eq
end D6RationalSpectralAST

