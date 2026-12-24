import D6SourceCoefficientSpectralBankActualAST
set_option linter.all false
namespace D6RationalSpectralAST
def rec3 {A:Type*}(a b c:A)(step:A→A→A→A):Nat→A
 | 0=>a
 | 1=>b
 | 2=>c
 | n+3=>step (rec3 a b c step n) (rec3 a b c step (n+1)) (rec3 a b c step (n+2))
def rec3Bank {A:Type*}(a b c:A)(step:A→A→A→A):(n:Nat)→Vector A (n+3)
 | 0=>#v[a,b,c]
 | n+1=>let xs:=rec3Bank a b c step n; xs.push (step (xs[n]'(by omega)) (xs[n+1]'(by omega)) (xs[n+2]'(by omega)))
theorem rec3Bank_read {A:Type*}(a b c:A)(step:A→A→A→A)(n i:Nat)(h:i<n+3):
 (rec3Bank a b c step n)[i]'h=rec3 a b c step i:=by
 induction n generalizing i with
 | zero=>
   have hi:i=0∨i=1∨i=2:=by omega
   rcases hi with rfl|rfl|rfl <;> rfl
 | succ n ih=>
   by_cases hi:i=n+3
   · subst i
     rw [rec3Bank,Vector.getElem_push_eq,ih,ih,ih,rec3]
   · have hh:i<n+3:=by omega
     rw [rec3Bank,Vector.getElem_push_lt hh,ih]
variable {A:Type*}[CommRing A]
def traceStep (r c b a:A)(x y z:A×A):A×A:=
 (c*z.1,c*z.2-b*AtlasPolynomialLift.total r y+a*AtlasPolynomialLift.total r x)
theorem trace_rec3 (r c b a:A)(n:Nat):rec3 (3,0) (c,0) (c*c,-2*b) (traceStep r c b a) n=AtlasPolynomialLift.trace r c b a n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   obtain _|_|_|n:=n
   · rfl
   · rfl
   · rfl
   · rw [rec3,AtlasPolynomialLift.trace,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
     rfl
def traceBank (r c b a:A):Vector (A×A) 82:=
 rec3Bank (3,0) (c,0) (c*c,-2*b) (traceStep r c b a) 79
theorem traceBank_read (r c b a:A)(i:Fin 82):
 (traceBank r c b a)[i.val]'i.isLt=AtlasPolynomialLift.trace r c b a i.val:=
 (rec3Bank_read _ _ _ _ 79 _ _).trans (trace_rec3 r c b a _)
def trace4Bank (r:A)(c b a:Fin 4→A):Vector (A×A) 82:=
 let t0:=traceBank r (c 0) (b 0) (a 0)
 let t1:=traceBank r (c 1) (b 1) (a 1)
 let t2:=traceBank r (c 2) (b 2) (a 2)
 let t3:=traceBank r (c 3) (b 3) (a 3)
 Vector.ofFn fun i=>AtlasPolynomialLift.pmul r (AtlasPolynomialLift.pmul r (AtlasPolynomialLift.pmul r (AtlasPolynomialLift.pmul r (1,0) t0[i.val]) t1[i.val]) t2[i.val]) t3[i.val]
theorem trace4Bank_read (r:A)(c b a:Fin 4→A)(i:Fin 82):
 (trace4Bank r c b a)[i.val]'i.isLt=AtlasPolynomialLift.tr4 r c b a i.val:=by
 simp [trace4Bank,traceBank_read,AtlasPolynomialLift.tr4]
def trace4BankFn (r:A)(c b a:Fin 4→A):Nat→A×A:=
 let bank:=trace4Bank r c b a
 fun n=>if h:n<82 then bank[n]'h else AtlasPolynomialLift.tr4 r c b a n
theorem trace4BankFn_eq (r:A)(c b a:Fin 4→A):trace4BankFn r c b a=AtlasPolynomialLift.tr4 r c b a:=by
 funext n
 unfold trace4BankFn
 split_ifs with h
 · exact trace4Bank_read r c b a ⟨n,h⟩
 · rfl
#print axioms rec3Bank_read
#print axioms traceBank_read
#print axioms trace4BankFn_eq
end D6RationalSpectralAST


