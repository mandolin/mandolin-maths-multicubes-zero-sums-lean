import D6SourceCoefficientSelectorBank
namespace AtlasD6SourceMultiCRT
open D6ActualAtlasJoin
def fixedSplicePort (i:Fin 364):Bool:=decide (327 ≤ i.val ∧ i.val < 360)
def staticNonzero (i:Fin 364):Bool:=decide (atlasBase i ≠ 0)
def spliceActive : List (Fin 364):= (List.finRange 364).filter (fun i=>!fixedSplicePort i)
def spliceZeroBase : List (Fin 364):= spliceActive.filter (fun i=>!staticNonzero i)
def spliceOneBase : List (Fin 364):= spliceActive.filter staticNonzero
theorem actual_splice_static_counts:
 spliceActive.length=331 ∧ spliceZeroBase.length=301 ∧ spliceOneBase.length=30 ∧
 (∀i:Fin 364,atlasBase i=0∨atlasBase i=1):=by decide +kernel
def spliceDeltaBank (v:Fin 364→ℤ):Vector ℤ 364:=
 Vector.ofFn fun i=>if fixedSplicePort i then 0 else if staticNonzero i then v i-atlasBase i else v i
def spliceBanked (d:Vector ℤ 364)(e:ℤ)(i:Fin 364):ℤ:=
 if fixedSplicePort i then (if i.val=359 then 1 else 0)
 else if staticNonzero i then atlasBase i+d[i.val]*e else d[i.val]*e
theorem spliceBanked_eq (v:Fin 364→ℤ)(e:ℤ):
 spliceBanked (spliceDeltaBank v) e=D6AtlasNeutralActual.splice atlasBase v e:=by
 funext i
 simp only [spliceBanked,spliceDeltaBank,Vector.getElem_ofFn,fixedSplicePort,staticNonzero,D6AtlasNeutralActual.splice]
 by_cases hf:327 ≤ i.val ∧ i.val < 360 <;> by_cases hz:atlasBase i=0 <;> simp [hf,hz]
#print axioms actual_splice_static_counts
#print axioms spliceBanked_eq
end AtlasD6SourceMultiCRT


