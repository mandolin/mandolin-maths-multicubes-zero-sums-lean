import D6GenericLabelFibre
namespace AtlasD6GenericLabelBasis
open Matrix Polynomial D6FormalActualPorts D6LiteralTapes D6Tag1ActualBasisPort
open GammaActualFixedBasis GammaActualKxLane D6Tag1ActualBasis AtlasD6GenericLabelPacks AtlasD6GenericLabelRows D6Tag1PhysicalVmat D6ActualVmat D6ActualProjectedTagOne
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
def basisData {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ):Matrix (Fin w) (Fin 24) (Six K):=fun r c=>liftSix (B r c)
def basisEval {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(d:Fin 364→A)(u i:PT):Matrix (Fin w) (Fin 24) PT:=
 fun r c=>(List.ofFn fun k : Fin 6=>if B r c k=0 then pConst 0 else pMul (pConst (B r c k:A)) (sourceUS u i k)).foldl (pAdd d) (pConst 0)
theorem basisEval_value {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i:PT):
 (basisEval B d u i).map (value φ d)=fixedEval (value φ d u) (value φ d i) (basisData B):=by
 ext r c
 change value φ d ((List.ofFn fun k : Fin 6=>if B r c k=0 then pConst 0 else pMul (pConst (B r c k:A)) (sourceUS u i k)).foldl (pAdd d) (pConst 0))=_
 rw [fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 unfold fixedEval GammaActualKxLane.value basisData
 apply Finset.sum_congr rfl
 intro k _
 by_cases hk:B r c k=0 <;> simp [hk,value_const,value_mul,liftSix,sourceUS_exact]
def basisKeep {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(r:Fin w)(c:Fin 24):Bool:=decide (∃ k:Fin 6,B r c k≠0)
lemma basisKeep_zero {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i:PT)(r:Fin w)(c:Fin 24)
 (hk:basisKeep B r c=false):value φ d (basisEval B d u i r c)=0:=by
 have hz:∀k:Fin 6,B r c k=0:=by simpa [basisKeep] using hk
 unfold basisEval
 simp [hz,value_add φ d _ _ hd,value_const]
def startCoeff {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(d:Fin 364→A)(a:Fin 24→PT)(r:Fin w)(k:Fin 6):PT:=
 (List.ofFn fun c:Fin 24=>if B r c k=0 then pConst 0 else pMul (pConst (B r c k:A)) (a c)).foldl (pAdd d) (pConst 0)
lemma startCoeff_value {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(a:Fin 24→PT)(r:Fin w)(k:Fin 6):
 value φ d (startCoeff B d a r k)=fixedCoeffs (basisData B) (fun c=>value φ d (a c)) r k:=by
 rw [startCoeff,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 unfold fixedCoeffs basisData
 apply Finset.sum_congr rfl
 intro c _
 by_cases hk:B r c k=0 <;> simp [hk,value_const,value_mul,liftSix]
def coefLive {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(r:Fin w)(k:Fin 6):Bool:=decide (∃c:Fin 24,B r c k≠0)
def startRead {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(d:Fin 364→A)(u i:PT)(a:Fin 24→PT)(r:Fin w):PT:=
 (List.ofFn fun k:Fin 6=>if coefLive B r k then pMul (startCoeff B d a r k) (sourceUS u i k) else pConst 0).foldl (pAdd d) (pConst 0)
theorem startRead_value {w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (u i:PT)(a:Fin 24→PT)(r:Fin w):
 value φ d (startRead B d u i a r)=fixedStart (value φ d u) (value φ d i) (basisData B) (fun c=>value φ d (a c)) r:=by
 rw [startRead,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 unfold fixedStart GammaActualKxLane.value
 apply Finset.sum_congr rfl
 intro k _
 by_cases hk:∃c:Fin 24,B r c k≠0
 · simp [coefLive,hk,value_mul,startCoeff_value B φ d hd,sourceUS_exact]
 · have hb:∀c:Fin 24,B r c k=0:=by simpa using hk
   simp [coefLive,hk,value_const,fixedCoeffs,basisData,liftSix,hb]
#print axioms basisEval_value
#print axioms startRead_value
end AtlasD6GenericLabelBasis