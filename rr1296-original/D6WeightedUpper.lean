import D6PhaseUpperClear
set_option linter.all false
namespace AtlasD6WeightedUpper
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
def portMatMul {n:Nat}(d:Fin 364→A)(M N:Matrix (Fin n) (Fin n) PT):Matrix (Fin n) (Fin n) PT:=
 fun i j=>(List.ofFn fun k:Fin n=>pMul (M i k) (N k j)).foldl (pAdd d) (pConst 0)
theorem portMatMul_read {n:Nat}(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(M N:Matrix (Fin n) (Fin n) PT):
 (portMatMul d M N).map (value φ d)=M.map (value φ d)*N.map (value φ d):=by
 ext i j
 change value φ d ((List.ofFn fun k:Fin n=>pMul (M i k) (N k j)).foldl (pAdd d) (pConst 0))=_
 rw [fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn,Matrix.mul_apply]
 simp [Function.comp_def,value_mul]
def portPowSucc {n:Nat}(d:Fin 364→A)(M:Matrix (Fin n) (Fin n) PT):Nat→Matrix (Fin n) (Fin n) PT
 | 0=>M
 | k+1=>portMatMul d (portPowSucc d M k) M
theorem portPowSucc_read {n:Nat}(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(M:Matrix (Fin n) (Fin n) PT)(k:Nat):
 (portPowSucc d M k).map (value φ d)=(M.map (value φ d))^(k+1):=by
 induction k with
 | zero=>simp [portPowSucc]
 | succ k ih=>rw [portPowSucc,portMatMul_read φ d hd,ih];exact (pow_succ _ _).symm
theorem portPowSucc_alpha (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(f:K[X])(hf:f.Monic)(α:AdjoinRoot f)
 (M:Matrix (Fin f.natDegree) (Fin f.natDegree) PT)(hM:M.map (value φ d)=alphaMatrix f hf α)(k:Nat):
 (portPowSucc d M k).map (value φ d)=alphaMatrix f hf (α^(k+1)):=by
 rw [portPowSucc_read φ d hd,hM]
 unfold alphaMatrix
 rw [map_pow]
def signPort (neg:Bool):PT:=pConst (if neg then (-1:A) else 1)
def signedWeightScale (q:PT)(sg:Bool)(k:Nat):PT:=sourcePow (pMul (sourcePow q 9) (signPort sg)) (k+1)
def weightLiteralE (d:Fin 364→A)(H K3 K6 q:PT)(sg:Bool)(k:Nat):PT:=
 pMul (pSub d (pMul (pMul (pConst 108) (sourcePow H 3)) K3) K6) (signedWeightScale q sg k)
theorem signedWeightScale_value (φ:A→+*K)(d:Fin 364→A)(q:PT)(sg:Bool)(k:Nat):
 value φ d (signedWeightScale q sg k)=(value φ d q^9*(if sg then (-1:K) else 1))^(k+1):=by
 cases sg <;> simp [signedWeightScale,sourcePow_value,value_mul,signPort,value_const,map_neg,map_one]
theorem weightLiteralE_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(H K3 K6 q:PT)(sg:Bool)(k:Nat):
 value φ d (weightLiteralE d H K3 K6 q sg k)=(108*value φ d H^3*value φ d K3-value φ d K6)*(value φ d q^9*(if sg then (-1:K) else 1))^(k+1):=by
 rw [weightLiteralE,value_mul,value_pSub φ d hd,signedWeightScale_value]
 simp only [value_mul,value_const,map_ofNat,sourcePow_value]
#print axioms portPowSucc_alpha
#print axioms weightLiteralE_value
end AtlasD6WeightedUpper