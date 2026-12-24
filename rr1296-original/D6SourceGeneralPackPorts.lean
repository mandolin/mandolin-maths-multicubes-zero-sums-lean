import D6SourceGeneralFourFold
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff AtlasD6PortMap AtlasD6PortOpsMap
variable {A B K:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
def generalPort (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q:C0)(a:Fin 24→PT)(j:Fin ((r+4)+(r+2)+r)):PT:=
 readKxPort d u i q (generalTypedStart r T d a j)
def generalPortA (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q:C0)(a:Fin 24→PT)(j:Fin (r+4)):PT:=
 generalPort r T d u i q a ⟨j.val,by omega⟩
def generalPortB (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q:C0)(a:Fin 24→PT)(j:Fin (r+2)):PT:=
 generalPort r T d u i q a ⟨r+4+j.val,by omega⟩
def generalPortC (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q:C0)(a:Fin 24→PT)(j:Fin r):PT:=
 generalPort r T d u i q a ⟨r+4+(r+2)+j.val,by omega⟩
lemma generalPort_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q:C0)(a:Fin 24→PT)(j:Fin ((r+4)+(r+2)+r)):
 D6FormalActualPorts.value φ d (generalPort r T d u i q a j)=(generalInitialPair r T (D6FormalActualPorts.value φ d∘a) j).ev (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)):=by
 unfold generalPort
 rw [readKxPort_value φ d hd,generalTypedStart_read φ d hd]
lemma generalPort_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q:C0)(a:Fin 24→PT)(j:Fin ((r+4)+(r+2)+r)):
 portMap f (generalPort r T d u i q a j)=generalPort r T (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (portMap f∘a) j:=by
 unfold generalPort
 rw [readKxPort_map f S hS d u i q _ (generalTypedStart_grounded S r T d a j),generalTypedStart_map]
theorem generalPorts_pack (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q:C0)(a:Fin 24→PT):
 let V:=D6FormalActualPorts.value φ d
 let f:=fun p:Pair K=>p.ev (V (toPort u)) (V (toPort i)) (V (toPort q))
 let v:=V∘a
 pol φ d (generalPortA r T d u i q a)=generalPackA r T f v ∧
 pol φ d (generalPortB r T d u i q a)=generalPackB r T f v ∧
 pol φ d (generalPortC r T d u i q a)=generalPackC r T f v:=by
 dsimp only
 simp only [pol,generalPackA,generalPackB,generalPackC,generalPortA,generalPortB,generalPortC,Function.comp_def,generalPort_read φ d hd]
 exact ⟨trivial,trivial,trivial⟩
#print axioms generalPorts_pack
#print axioms generalPort_map
end AtlasD6SourceCell
