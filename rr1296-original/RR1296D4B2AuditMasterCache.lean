import RR1296D4B2AuditMasterCache0
import RR1296D4B2AuditMasterCache1
import RR1296D4B2AuditMasterCache2
import RR1296D4B2AuditMasterCache3
import RR1296D4B2AuditMasterCache4
import RR1296D4B2AuditMasterCache5
import RR1296D4B2AuditMasterCache6
import RR1296D4B2AuditMasterCache7
import RR1296D4B2AuditMasterCache8
import RR1296D4B2AuditKernelPilot
namespace RR1296D4B2AuditMasterCache
open Multicubes RR1296D4B2MasterAllRows RR1296D4B2MasterSelectedColumns RR1296D4B2AuditComputableMatrix RR1296D4B2AuditSourceLift RR1296D4B2AuditFourArithmetic RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2OldRowsFromCKernel RR1296D4B2FullPhysicalSplit RR1296D4B2ActualLabelB0FullSource RR1296D4B2AuditKernelPilot RR1296D4B2ActualPivotScalarReduction
set_option maxHeartbeats 1500000
def compactMaster (g:Fin 9)(h:Nat)(j:Fin 66):Four:=
 if g.val=0 then RR1296D4B2AuditMasterCache0.cached ⟨h%3,by omega⟩ j
 else if g.val=1 then RR1296D4B2AuditMasterCache1.cached ⟨h%3,by omega⟩ j
 else if g.val=2 then RR1296D4B2AuditMasterCache2.cached ⟨h%6,by omega⟩ j
 else if g.val=3 then RR1296D4B2AuditMasterCache3.cached ⟨h%6,by omega⟩ j
 else if g.val=4 then RR1296D4B2AuditMasterCache4.cached ⟨h%2,by omega⟩ j
 else if g.val=5 then RR1296D4B2AuditMasterCache5.cached ⟨h%4,by omega⟩ j
 else if g.val=6 then RR1296D4B2AuditMasterCache6.cached ⟨h%8,by omega⟩ j
 else if g.val=7 then RR1296D4B2AuditMasterCache7.cached ⟨h%8,by omega⟩ j
 else RR1296D4B2AuditMasterCache8.cached ⟨h%2,by omega⟩ j
lemma compactMaster_eq (g:Fin 9)(h:Nat)(j:Fin 66):compactMaster g h j=liftRaw (wholeRaw g.val h j):=by
 fin_cases g <;> simp [compactMaster,wholeRaw,RR1296D4B2AuditMasterCache0.cached_eq,RR1296D4B2AuditMasterCache1.cached_eq,RR1296D4B2AuditMasterCache2.cached_eq,RR1296D4B2AuditMasterCache3.cached_eq,RR1296D4B2AuditMasterCache4.cached_eq,RR1296D4B2AuditMasterCache5.cached_eq,RR1296D4B2AuditMasterCache6.cached_eq,RR1296D4B2AuditMasterCache7.cached_eq,RR1296D4B2AuditMasterCache8.cached_eq]
def cachedMatrix (b:RRLabel)(r:Fin (nfix b))(j:Fin (rankWidth b)):Four:=
 compactMaster (fgroup b r) (fdesc b r).2 (fastIndex b (fgroup b r) (cCol b j))
lemma cachedMatrix_eq (b:RRLabel)(r:Fin (nfix b))(j:Fin (rankWidth b)):
 cachedMatrix b r j=liftFour (fastSample b r j):=by
 unfold cachedMatrix fastSample fastFrozen
 exact compactMaster_eq _ _ _
def cachedInput (b:RRLabel):List (List Four):=
 (List.finRange (nfix b)).map fun r=>
  (List.finRange (nfix b+18)).map fun j=>cachedMatrix b r (leadCol b j)
lemma cachedInput_eq (b:RRLabel):cachedInput b=auditInput b:=by
 simp [cachedInput,auditInput,cachedMatrix_eq]
def cachedFull (b:RRLabel):List (List Four):=
 (List.finRange (nfix b)).map fun r=>(List.finRange (rankWidth b)).map fun j=>cachedMatrix b r j
#print axioms compactMaster_eq
#print axioms cachedMatrix_eq
#print axioms cachedInput_eq
end RR1296D4B2AuditMasterCache



