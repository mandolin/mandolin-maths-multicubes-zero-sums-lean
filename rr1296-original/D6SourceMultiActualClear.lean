import D6SourceMultiActualUpperIdentity
import D6MultiWeightedClear
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open D6FormalActualPorts D6Tag1InputBridge D6Tag1ActualCRT
variable {A K I ι:Type*}[CommRing A][Field K][Fintype I][Fintype ι]
local notation "RP" => GammaActualRawAST.Port I A
def actualAggregateSlot (N:ι→RP)(wt:ι→Nat):RP:=⟨∏i,(N i).num^wt i,fun j=>∑i,(N i).den j*wt i⟩
theorem actualAggregateSlot_value (φ:A→+*K)(d:I→A)(N:ι→RP)(wt:ι→Nat):
 value φ d (adopt (actualAggregateSlot N wt))=∏i,value φ d (adopt (N i))^wt i:=by
 simp only [value,adopt,actualAggregateSlot,map_prod,map_pow,div_pow,Finset.prod_div_distrib]
 congr 1
 simp only [m,map_prod,map_pow,←Finset.prod_pow,←pow_mul]
 simp only [←Finset.prod_pow_eq_pow_sum]
 exact Finset.prod_comm
theorem actualAggregateClear_eq (d:I→A)(N:ι→RP)(wt:ι→Nat)(H S Z E:RP):
 GammaActualRawAST.clearData d N wt H S Z E=
 GammaActualRawAST.clearData d (fun _:Fin 1=>actualAggregateSlot N wt) (fun _=>1) H S Z E:=by
 simp [GammaActualRawAST.clearData,actualAggregateSlot]
def actualNormalize (raw:Fin 4→A)(o:A×A×A×A×A):A×A×A×A×A:=
 let t:=raw 0
 let a:=raw 1
 let b:=raw 2
 let c:=raw 3
 (o.1,t*o.2.1+o.1*a,t*o.2.2.1+o.1*b,t^2*o.2.2.2.1+o.1*c,
  err o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 o.1 t a b c)
theorem actualAggregateNormalize (φ:A→+*K)(hi:Function.Injective φ)(d:I→A)(raw:Fin 4→A)
 (hd:∀i,φ (d i)≠0)(N:ι→RP)(wt:ι→Nat)(H S Z E:RP)
 (h:4*value φ d (adopt Z)^3-value φ d (adopt S)^6+value φ d (adopt H)^6=
  (∏i,value φ d (adopt (N i))^wt i)*value φ d (adopt E)):
 let o:=actualNormalize raw (GammaActualRawAST.clearData d N wt H S Z E)
 o.1=(∏i,(N i).num^wt i) ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
 rw [actualAggregateClear_eq]
 rw [←actualAggregateSlot_value] at h
 let v:=GammaActualRawAST.clearData d (fun _:Fin 1=>actualAggregateSlot N wt) (fun _=>1) H S Z E
 have hv:4*v.2.2.2.1^3-v.2.2.1^6+v.2.1^6=v.1*v.2.2.2.2:=cleared_one_terminal φ hi d hd _ H S Z E h
 constructor
 · change v.1=_
   unfold v
   rw [cleared_one_literal]
   rfl
 · exact actual_normalize v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 v.1 (raw 0) (raw 1) (raw 2) (raw 3) hv
#print axioms actualAggregateNormalize
end AtlasD6SourceMultiCRT
