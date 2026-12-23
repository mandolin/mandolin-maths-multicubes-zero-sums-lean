import D6CleanPhysicalLitSource
namespace AtlasD6ActualNExpr
open AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6PhysicalLitSource D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualBasisPort
open GammaActualKxLane GammaActualFixedBasis GammaActualFixedNorExpr GammaActualFixedCorporate GammaActualIntegralLiterals GammaActualIntegralFixedHandoff
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
noncomputable section
local notation "PT" => Port (Fin 364) A
def startPE (d:Fin 364→A)(a:Fin 24→PT)(r:Fin 30):PE (Fin 364) A:=
 .lit ⟨startCoeff d a r,pConst 0⟩
lemma read_startPE (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(a:Fin 24→PT)(r:Fin 30):
 readExpr φ d (startPE d a r)=fixedStartExpr D6Tag1ActualBasis.sourceBasis (fun c=>value φ d (a c)) r := by
 simp only [startPE,readExpr,PhysicalKx.read,fixedStartExpr,value_const,map_zero]
 congr 2
 funext k
 exact startCoeff_value φ d hd a r k
def packPE (d:Fin 364→A)(a:Fin 24→PT)(b k:Nat):PE (Fin 364) A:=
 sumsPE (Finset.univ.toList.map (fun r:Fin 30=>if (D6Tag1G8.ab r).2=b ∧ (D6Tag1G8.ab r).1=k then startPE d a r else zlit))
lemma read_packPE (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(a:Fin 24→PT)(b:Nat):
 readExpr φ d ∘ packPE d a b=actualPackExpr D6Tag1G8.ab (fixedStartExpr D6Tag1ActualBasis.sourceBasis (fun c=>value φ d (a c))) b := by
 funext k
 simp only [Function.comp_apply,packPE,read_sums,actualPackExpr,List.map_map]
 congr 1
 apply List.map_congr_left
 intro r hr
 by_cases h:(D6Tag1G8.ab r).2=b ∧ (D6Tag1G8.ab r).1=k <;> simp [Function.comp_def,h,read_startPE φ d hd,read_zlit]
def nPE (d:Fin 364→A)(a:Fin 24→PT):Nat→PE (Fin 364) A:=
 pNorE pP (packPE d a 0) (packPE d a 1) (packPE d a 2)
theorem read_nPE (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(a:Fin 24→PT):
 readExpr φ d ∘ nPE d a=nExpr D6Tag1G8.ab D6Tag1ActualBasis.sourceBasis (fun c=>value φ d (a c)) := by
 simp only [nPE,read_pNorE,read_pP,read_packPE φ d hd,nExpr]
#print axioms read_nPE
end
end AtlasD6ActualNExpr