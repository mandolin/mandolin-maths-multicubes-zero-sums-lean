import D6SourceGeneralNorm
import D6SourceGeneralHEval
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualFixedBasis D6LiteralTapes D6Tag1FixedDV
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "PA" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
local notation "AT" => SourceAtom (Fin 364) A
def generalInitialPair (r:Nat)(T:LabelBasis r)(a:Fin 24→K)(j:Fin ((r+4)+(r+2)+r)):Pair K:=
 ⟨fun k=>∑ c:Fin 24,(T j c k:K)*a c,0⟩
lemma generalStartCell_value (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(a:Fin 24→PA)(j:Fin ((r+4)+(r+2)+r))(k:Fin 6):
 D6FormalActualPorts.value φ d (toPort (generalStartCell r T d a j k))=∑ c:Fin 24,(T j c k:K)*D6FormalActualPorts.value φ d (a c):=by
 unfold generalStartCell cellSum
 rw [cellFold_port,List.map_ofFn,fold_left_value φ d hd,toPort_plain,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 apply Finset.sum_congr rfl
 intro c _
 simp only [Function.comp_def,startCellTerm_port]
 split_ifs with h
 · simp [h,value_const]
 · simp [value_mul,value_const,map_intCast]
lemma generalTypedStart_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(a:Fin 24→PA)(j:Fin ((r+4)+(r+2)+r)):
 (generalTypedStart r T d a j).read φ d=generalInitialPair r T (D6FormalActualPorts.value φ d∘a) j:=by
 unfold generalTypedStart SourceKx.read SourceKx.port PhysicalKx.read generalInitialPair
 simp only [Function.comp_def,generalStartCell_value φ d hd,toPort_plain,value_const,map_zero]
def generalPairNorm (r:Nat)(T:LabelBasis r)(u i q eu ei:K)(a:Fin 24→K):List (Pair K):=
 pairNor u i q eu ei
 (List.ofFn fun j:Fin (r+4)=>generalInitialPair r T a ⟨j.val,by omega⟩)
 (List.ofFn fun j:Fin (r+2)=>generalInitialPair r T a ⟨r+4+j.val,by omega⟩)
 (List.ofFn fun j:Fin r=>generalInitialPair r T a ⟨r+4+(r+2)+j.val,by omega⟩)
 [scalarPair (-8192),scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 128]
theorem sourceNormGeneral_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q eu ei:C0)(a:Fin 24→PA):
 let V:=D6FormalActualPorts.value φ d
 (sourceNormGeneral r T d u i q eu ei a).map (SourceAtom.read φ d)=
 generalPairNorm r T (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)) (V∘a):=by
 simp only [sourceNormGeneral,generalA,generalB,generalC,sourcePOL,generalPairNorm,atomNor_read φ d hd,List.map_ofFn,Function.comp_def,SourceAtom.read,generalTypedStart_read φ d hd,List.map_cons,List.map_nil,map_neg,map_ofNat,map_zero]
#print axioms sourceNormGeneral_read
end AtlasD6SourceCell
