import D6MultiWeightedAlpha
set_option linter.all false
namespace AtlasD6MultiUpper
open Matrix Polynomial AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore D6PhysicalActualELiteral
open AtlasD6WeightedUpper AtlasD6PhaseUpper
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port (Fin 364) A
def portProduct (L:List PA):PA:=L.foldl pMul (pConst 1)
lemma portProduct_read_aux (φ:A→+*K)(d:Fin 364→A)(L:List PA)(x:PA):
 value φ d (L.foldl pMul x)=value φ d x*(L.map (value φ d)).prod:=by
 induction L generalizing x with
 | nil=>simp
 | cons a L ih=>simp only [List.foldl_cons,List.map_cons,List.prod_cons,ih,value_mul,mul_assoc]
lemma portProduct_read (φ:A→+*K)(d:Fin 364→A)(L:List PA):
 value φ d (portProduct L)=(L.map (value φ d)).prod:=by
 unfold portProduct;rw [portProduct_read_aux,value_const,map_one,one_mul]
def multiScale {m:Nat}(q:Fin m→PA)(sg:Fin m→Bool)(wt:Fin m→Nat):PA:=
 portProduct (List.ofFn fun i:Fin m=>sourcePow (pMul (sourcePow (q i) 9) (signPort (sg i))) (wt i))
theorem multiScale_read (φ:A→+*K)(d:Fin 364→A){m:Nat}(q:Fin m→PA)(sg:Fin m→Bool)(wt:Fin m→Nat):
 value φ d (multiScale q sg wt)=∏ i,(value φ d (q i)^9*(if sg i then (-1:K) else 1))^wt i:=by
 unfold multiScale
 rw [portProduct_read,List.map_ofFn,List.prod_ofFn]
 apply Finset.prod_congr rfl
 intro i _
 cases h:sg i <;> simp [Function.comp_apply,value_mul,sourcePow_value,signPort,h,value_const,map_neg]
structure MultiPhysical (A:Type*) (m:Nat) where
 N:Fin m→Port (Fin 364) A
 H:Port (Fin 364) A
 S:Port (Fin 364) A
 Z:Port (Fin 364) A
 E:Port (Fin 364) A
noncomputable def multiUpperTape (negate:Bool) {m:Nat} (sg:Fin m→Bool)(wt:Fin m→Nat)
 (d raw:Fin 364→A)(q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA){n:Nat}(hn:n=33):MultiPhysical A m:=
 let Mi:=fun i=>tag1MAdapt d (D i) F (Ef i) (α i) (e i) n hn
 let M:=orderedPortProduct d (repeatSlots Mi wt)
 let p:=fun i:Fin n=>phiBank raw (Fin.cast hn i)
 let o:=phaseHsw negate d raw hn M g
 let K3:=literalRawK d F hn M p g 2
 let K6:=literalRawK d F hn M p (phaseXBank negate) 5
 let N:=fun i=>pMul (signPort (sg i)) (physicalSlotN d (D i) F (Ef i) (α i) (e i))
 let E:=pMul (pSub d (pMul (pMul (pConst 108) (sourcePow o.1 3)) K3) K6) (multiScale q sg wt)
 ⟨N,o.1,o.2.1,literalZ o.1 o.2.2,E⟩
#print axioms multiScale_read
end AtlasD6MultiUpper