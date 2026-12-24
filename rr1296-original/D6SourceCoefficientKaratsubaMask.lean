import D6SourceCoefficientActualStartupASTAll22
set_option linter.all false
namespace D6Tag1DnormActual
variable {S:Type*}[CommRing S]
def karaMul (d:Nat→S):(k:Nat)→(Fin (2^k)→S)→(Fin (2^k)→S)→(Fin (2^k)→S)
 | 0,A,B=>fun _=>A 0*B 0
 | k+1,A,B=>
   let L:=lower k A;let H:=upper k A
   let M:=lower k B;let N:=upper k B
   let p:=karaMul d k L M
   let q:=karaMul d k H N
   let r:=karaMul d k (L+H) (M+N)
   join k (p+d k • q) (r-p-q)
theorem karaMul_eq (d:Nat→S)(k:Nat)(A B:Fin (2^k)→S):
 karaMul d k A B=mulAt d k A B:=by
 induction k with
 | zero=>
   funext m
   fin_cases m
   simp [karaMul,mulAt,mulK,xorMask,maskPrefix,Fin.sum_univ_one]
 | succ k ih=>
   apply split_inj k
   · rw [karaMul,lower_join,mul_lower,ih,ih]
   · rw [karaMul,upper_join,mul_upper,ih,ih,ih,mulAt_addL,mulAt_addR,mulAt_addR]
     abel
#print axioms karaMul_eq
end D6Tag1DnormActual

