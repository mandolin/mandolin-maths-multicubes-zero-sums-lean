import D6CleanPhysicalReplayEval
namespace AtlasD6ActualStarterHN
open Polynomial D6FormalActualPorts D6Tag1FixedDV GammaActualKxLane GammaActualFixedNorExpr GammaActualIntegralFixedHandoff GammaActualFixedOneReplay GammaActualFixedBasis
open AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6PhysicalLitSource AtlasD6ActualNExpr AtlasD6PhysicalReplayEval
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def H (d:Fin 364→A)(u i q eu ei:PT)(k:Nat):PhysicalKx (Fin 364) A :=
 replay d u i q eu ei (pH k)
noncomputable def N (d:Fin 364→A)(u i q eu ei:PT)(a:Fin 24→PT)(k:Nat):PhysicalKx (Fin 364) A :=
 replay d u i q eu ei (if k<34 then nPE d a k else zlit)
lemma H_read (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)(k:Nat):
 (H d u i q eu ei k).read φ d =(hExpr D6PhysicalTag1.tag1 k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei) := by
 unfold H
 rw [read_replay φ d hd]
 have h:=congrFun (read_pH (I:=Fin 364) φ d) k
 rw [Function.comp_apply] at h
 rw [h]
lemma N_read (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)(a:Fin 24→PT)(k:Nat)(hk:k<34):
 (N d u i q eu ei a k).read φ d =(actualTake (nExpr D6Tag1G8.ab D6Tag1ActualBasis.sourceBasis (fun j=>value φ d (a j))) 34 k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei) := by
 unfold N
 rw [read_replay φ d hd,if_pos hk,actualTake,if_pos hk]
 have h:=congrFun (read_nPE φ d hd a) k
 rw [Function.comp_apply] at h
 rw [h]
lemma H_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)
 (hU:value φ d u^3=2+value φ d q*value φ d eu)(hI:value φ d i^2= -1+value φ d q*value φ d ei)(k:Nat):
 value φ d (kxVal d u i q (H d u i q eu ei k))=(prodH D6PhysicalTag1.tag1 (value φ d u) (value φ d i)).coeff k := by
 rw [kxVal_read φ d hd,H_read φ d hd,replay_eval _ _ _ _ _ hU hI]
 exact (eval_h_actual D6PhysicalTag1.tag1 (value φ d u) (value φ d i) (value φ d q)).1 k
lemma N_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)(a:Fin 24→PT)
 (hU:value φ d u^3=2+value φ d q*value φ d eu)(hI:value φ d i^2= -1+value φ d q*value φ d ei)(k:Nat)(hk:k<34):
 value φ d (kxVal d u i q (N d u i q eu ei a k))=(normP D6Tag1G8.ab (fixedStart (value φ d u) (value φ d i) D6Tag1ActualBasis.sourceBasis (fun j=>value φ d (a j)))).coeff k := by
 rw [kxVal_read φ d hd,N_read φ d hd _ _ _ _ _ _ _ hk,replay_eval _ _ _ _ _ hU hI,actualTake,if_pos hk]
 exact (eval_norm_actual D6Tag1G8.ab D6Tag1ActualBasis.sourceBasis (fun j=>value φ d (a j)) (value φ d u) (value φ d i) (value φ d q)).1 k
#print axioms H_read
#print axioms N_read
#print axioms H_value
#print axioms N_value
end AtlasD6ActualStarterHN