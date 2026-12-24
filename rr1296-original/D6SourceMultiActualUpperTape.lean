import D6SourceMultiHsw
import D6SourceMultiSlotN
import D6SourceMultiMatrixFold
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Matrix Polynomial AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore D6PhysicalActualELiteral
open AtlasD6WeightedUpper AtlasD6PhaseUpper AtlasD6MultiUpper AtlasD6SourceExactAudit
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port (I) A
def actualPortProduct (L:List PA):PA:=L.foldl pMul (pConst 1)
lemma actualPortProduct_read_aux (φ:A→+*K)(d:I→A)(L:List PA)(x:PA):
 value φ d (L.foldl pMul x)=value φ d x*(L.map (value φ d)).prod:=by
 induction L generalizing x with
 | nil=>simp
 | cons a L ih=>simp only [List.foldl_cons,List.map_cons,List.prod_cons,ih,value_mul,mul_assoc]
lemma actualPortProduct_read (φ:A→+*K)(d:I→A)(L:List PA):
 value φ d (actualPortProduct L)=(L.map (value φ d)).prod:=by
 unfold actualPortProduct;rw [actualPortProduct_read_aux,value_const,map_one,one_mul]
def genericSignPort (sg:Bool):PA:=pConst (if sg then (-1:A) else 1)
def actualMultiScale {m:Nat}(q:Fin m→PA)(sg:Fin m→Bool)(wt:Fin m→Nat):PA:=
 actualPortProduct (List.ofFn fun i:Fin m=>sourcePow (pMul (sourcePow (q i) 9) (genericSignPort (sg i))) (wt i))
theorem actualMultiScale_read (φ:A→+*K)(d:I→A){m:Nat}(q:Fin m→PA)(sg:Fin m→Bool)(wt:Fin m→Nat):
 value φ d (actualMultiScale q sg wt)=∏ i,(value φ d (q i)^9*(if sg i then (-1:K) else 1))^wt i:=by
 unfold actualMultiScale
 rw [actualPortProduct_read,List.map_ofFn,List.prod_ofFn]
 apply Finset.prod_congr rfl
 intro i _
 cases h:sg i <;> simp [Function.comp_apply,value_mul,sourcePow_value,genericSignPort,h,value_const,map_neg]
structure ActualMultiPhysical (I A:Type*) (m:Nat) where
 N:Fin m→Port (I) A
 H:Port (I) A
 S:Port (I) A
 Z:Port (I) A
 E:Port (I) A
noncomputable def actualMultiUpperTape (eps:A) {m:Nat} (sg:Fin m→Bool)(wt:Fin m→Nat)
 (d:I→A)(rawPhi:Fin 33→A)(q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA){n:Nat}(hn:n=33):ActualMultiPhysical I A m:=
 let Mi:=fun i=>genericMAdapt d (D i) F (Ef i) (α i) (e i) n hn
 let M:=sourceOrderedProduct d (repeatSlots Mi wt)
 let p:=fun i:Fin n=>pConst (rawPhi (Fin.cast hn i))
 let o:=multiHsw eps d hn M p g
 let K3:=genericRawK d F hn M p g 2
 let K6:=genericRawK d F hn M p (multiXBank eps) 5
 let N:=fun i=>pMul (genericSignPort (sg i)) (genericPhysicalSlotN d (D i) F (Ef i) (α i) (e i))
 let E:=pMul (pSub d (pMul (pMul (pConst 108) (sourcePow o.1 3)) K3) K6) (actualMultiScale q sg wt)
 ⟨N,o.1,o.2.1,literalZ o.1 o.2.2,E⟩
#print axioms actualMultiScale_read
end AtlasD6SourceMultiCRT
