import D6WeightedClear
set_option linter.all false
namespace AtlasD6WeightedUpper
open D6FormalActualPorts D6Tag1InputBridge D6Tag1ActualCRT
variable {A K ι:Type*}[CommRing A][Field K][Fintype ι]
local notation "RPT" => GammaActualRawAST.Port (Fin 364) A
def aggregateSlot (N : ι→RPT)(wt : ι→Nat):RPT :=
  ⟨∏ i,(N i).num^wt i,fun j=>∑ i,(N i).den j*wt i⟩
theorem aggregateSlot_value (φ : A→+*K)(d : Fin 364→A)(N : ι→RPT)(wt : ι→Nat):
  value φ d (adopt (aggregateSlot N wt))=∏ i,value φ d (adopt (N i))^wt i := by
  simp only [value,adopt,aggregateSlot,map_prod,map_pow,div_pow,Finset.prod_div_distrib]
  congr 1
  simp only [m,map_prod,map_pow,←Finset.prod_pow,←pow_mul]
  simp only [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm
theorem aggregateClear_eq (d : Fin 364→A)(N : ι→RPT)(wt : ι→Nat)(H S Z E : RPT):
    GammaActualRawAST.clearData d N wt H S Z E=tag1Clear d (aggregateSlot N wt) H S Z E := by
  simp [GammaActualRawAST.clearData,tag1Clear,aggregateSlot]
theorem aggregateClearNormalize (φ : A→+*K)(hi : Function.Injective φ)(d raw : Fin 364→A)
  (hd : ∀i,φ (d i)≠0)(N : ι→RPT)(wt : ι→Nat)(H S Z E : RPT)
  (h : 4*value φ d (adopt Z)^3-value φ d (adopt S)^6+value φ d (adopt H)^6=
    (∏ i,value φ d (adopt (N i))^wt i)*value φ d (adopt E)):
  let o := tag1Normal raw (GammaActualRawAST.clearData d N wt H S Z E)
  o.1=(∏ i,(N i).num^wt i) ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 := by
  rw [aggregateClear_eq]
  apply sameTag1ClearNormal φ hi d raw hd
  rw [aggregateSlot_value]
  exact h
#print axioms aggregateClearNormalize
end AtlasD6WeightedUpper