import D6SourceTagZeroRows
import D6SourceTapeLocal
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6ActualMovingTwo Polynomial GammaActualActiveFloor
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
def zeroA (v:Fin 24→PT)(i:Fin 10):PT:=v ⟨i.val,by omega⟩
def zeroB (v:Fin 24→PT)(i:Fin 8):PT:=v ⟨10+i.val,by omega⟩
def zeroC (v:Fin 24→PT)(i:Fin 6):PT:=v ⟨18+i.val,by omega⟩
def zeroNorm (d:Fin 364→A)(v:Fin 24→PT):Fin 28→PT:=
 let a:=zeroA v
 let b:=zeroB v
 let c:=zeroC v
 addT d (addT d (cubeT d a) (mt d poleP (addT d (cubeT d b) (mt d poleP (cubeT d c))))) (negT (sc (pConst 3) (mt d poleP (mt d (mt d a b) c))))
def zeroStartup (d:Fin 364→A)(v:Fin 24→PT):Stage A 1 28 1:=
 ⟨fun _=>pConst 1,zeroNorm d v,fun _=>pConst 0⟩
theorem zeroStartup_residual (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(q:A)(v:Fin 24→PT):
 D6Tag1PhysicalOrchestration.residual φ d q (norm3 GammaActualLowerTerminal.P (pol φ d (zeroA v)) (pol φ d (zeroB v)) (pol φ d (zeroC v))) (zeroStartup d v):=by
 unfold D6Tag1PhysicalOrchestration.residual zeroStartup zeroNorm
 dsimp only
 simp only [cubeT,pol_add φ d hd,pol_mul φ d hd,pol_neg,pol_sc,pole_P_physical,value_const,map_ofNat]
 have h1:pol φ d (fun _:Fin 1=>pConst (I:=Fin 364) (1:A))=1:=by simp [pol,D6LiteralTapes.polyOf,Fin.sum_univ_succ,value_const]
 have h0:pol φ d (fun _:Fin 1=>pConst (I:=Fin 364) (0:A))=0:=by simp [pol,D6LiteralTapes.polyOf,Fin.sum_univ_succ,value_const]
 rw [h1,h0]
 unfold norm3
 ring
#print axioms zeroStartup_residual
end AtlasD6SourceLabel