import D6SourceCoefficientKaratsubaActualDmul
import D6SourceCoefficientScalarPowerBanks
set_option linter.all false
namespace D6Tag1DnormActual
variable {S:Type*}[CommRing S][DecidableEq S]
def nonzeroCount {n:Nat}(A:Fin n→S):Nat:=(Finset.univ.filter (fun i=>A i ≠ 0)).card
def hybridMul (d:Nat→S):(k:Nat)→(Fin (2^k)→S)→(Fin (2^k)→S)→(Fin (2^k)→S)
 | 0,A,B=>fun _=>A 0*B 0
 | k+1,A,B=>
   if nonzeroCount A*nonzeroCount B ≤ 3^(k+1) then mulAt d (k+1) A B
   else
     let L:=lower k A;let H:=upper k A
     let M:=lower k B;let N:=upper k B
     let p:=hybridMul d k L M
     let q:=hybridMul d k H N
     let r:=hybridMul d k (L+H) (M+N)
     join k (p+d k • q) (r-p-q)
theorem hybridMul_eq (d:Nat→S)(k:Nat)(A B:Fin (2^k)→S):
 hybridMul d k A B=mulAt d k A B:=by
 induction k with
 | zero=>
   funext m
   fin_cases m
   simp [hybridMul,mulAt,mulK,xorMask,maskPrefix,Fin.sum_univ_one]
 | succ k ih=>
   rw [hybridMul]
   split_ifs
   · rfl
   · apply split_inj k
     · rw [lower_join,mul_lower,ih,ih]
     · rw [upper_join,mul_upper,ih,ih,ih,mulAt_addL,mulAt_addR,mulAt_addR]
       abel
#print axioms hybridMul_eq
end D6Tag1DnormActual
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasD6RingMap AtlasSixBridge D6Tag1DnormActual D6ActualJbase
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def hybridDmul (d:Nat→B)(A C:Fin 16→Fin 6→B):Fin 16→Fin 6→B:=
 fun m=>decode (hybridMul (fun i=>scalar (d i)) 4 (fun j=>enc (A j)) (fun j=>enc (C j)) m)
theorem hybridDmul_eq (d:Nat→B)(A C:Fin 16→Fin 6→B):
 hybridDmul d A C=AtlasXorPower.dmul AtlasSix.mul (dsFour d) A C:=by
 funext m
 rw [hybridDmul,hybridMul_eq,encoded_mulAt_dmul,decode_enc]
theorem actualHybridDmul_eq (f:P→+*B)(A C:Fin 16→Fin 6→B):
 hybridDmul (deltaAST f) A C=AtlasXorPower.dmul AtlasSix.mul (dsAST f) A C:=by
 rw [hybridDmul_eq]
 rfl
def hybridPowerBank (d:Nat→B)(K:Fin 16→Fin 6→B):(n:Nat)→Vector (Fin 16→Fin 6→B) (n+1)
 | 0=>#v[AtlasXorPower.unitTape]
 | n+1=>let b:=hybridPowerBank d K n; b.push (hybridDmul d (b[n]'(by omega)) K)
theorem hybridPowerBank_read (d:Nat→B)(K:Fin 16→Fin 6→B)(n i:Nat)(h:i<n+1):
 (hybridPowerBank d K n)[i]'h=AtlasXorPower.powerTape AtlasSix.mul (dsFour d) K i:=by
 induction n generalizing i with
 | zero=>
   have hi:i=0:=by omega
   subst i;simp [hybridPowerBank,AtlasXorPower.powerTape]
 | succ n ih=>
   by_cases hi:i=n+1
   · subst i
     rw [hybridPowerBank,Vector.getElem_push_eq,ih,hybridDmul_eq,AtlasXorPower.powerTape]
   · have hh:i<n+1:=by omega
     rw [hybridPowerBank,Vector.getElem_push_lt hh,ih]
theorem actualHybridPowerBank_eq (f:P→+*B):
 hybridPowerBank (deltaAST f) (kAST f) 81=actualPowerBank f:=by
 apply Vector.ext
 intro i hi
 rw [hybridPowerBank_read,actualPowerBank,powerTapeBank_read]
 rfl
#print axioms hybridDmul_eq
#print axioms actualHybridPowerBank_eq
end
end D6RationalStartupAST


