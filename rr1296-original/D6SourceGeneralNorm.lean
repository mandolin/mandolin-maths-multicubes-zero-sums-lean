import D6SourceGeneralHMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6PortLocality D6FormalActualPorts
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "PA" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
local notation "KP" => SourceKx (Fin 364) A
local notation "AT" => SourceAtom (Fin 364) A
abbrev LabelBasis (r:Nat):Type:=Fin ((r+4)+(r+2)+r)→Fin 24→Fin 6→Int
def generalStartCell (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA)(j:Fin ((r+4)+(r+2)+r))(k:Fin 6):C0:=
 cellSum d (List.ofFn fun c:Fin 24=>startCellTerm (T j c k) (a c))
def generalTypedStart (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA)(j:Fin ((r+4)+(r+2)+r)):KP:=
 ⟨generalStartCell r T d a j,.plain 0⟩
def generalA (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA):List AT:=
 List.ofFn fun j:Fin (r+4)=>.kx (generalTypedStart r T d a ⟨j.val,by omega⟩)
def generalB (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA):List AT:=
 List.ofFn fun j:Fin (r+2)=>.kx (generalTypedStart r T d a ⟨r+4+j.val,by omega⟩)
def generalC (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA):List AT:=
 List.ofFn fun j:Fin r=>.kx (generalTypedStart r T d a ⟨r+4+(r+2)+j.val,by omega⟩)
def sourcePOL:List AT:=[.scalar (-8192),.scalar 0,.scalar 0,.scalar 0,.scalar 0,.scalar 0,.scalar 128]
def sourceNormGeneral (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA):List AT:=
 atomNor d u i q eu ei (generalA r T d a) (generalB r T d a) (generalC r T d a) sourcePOL
theorem sourceNormGeneral_tag1 (d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA):
 sourceNormGeneral 8 D6Tag1ActualBasis.B d u i q eu ei a=sourceNorm0 d u i q eu ei a:=rfl
lemma generalStartCell_grounded (S:Subring A)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA)(j:Fin ((r+4)+(r+2)+r))(k:Fin 6):
 Grounded S (generalStartCell r T d a j k):=by
 unfold generalStartCell cellSum
 apply grounded_fold S d _ _ (grounded_plain S 0 S.zero_mem)
 intro x hx
 obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hx
 exact startCellTerm_grounded S _ _
lemma generalStartCell_map (f:A→+*B)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA)(j:Fin ((r+4)+(r+2)+r))(k:Fin 6):
 cellMap f (generalStartCell r T d a j k)=generalStartCell r T (f∘d) (portMap f∘a) j k:=by
 unfold generalStartCell cellSum
 rw [cellMap_fold,List.map_ofFn]
 simp only [Function.comp_def,startCellTerm_map,cellMap_plain,map_zero]
lemma generalTypedStart_grounded (S:Subring A)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA)(j:Fin ((r+4)+(r+2)+r)):
 GroundedKx S (generalTypedStart r T d a j):=fun k=>generalStartCell_grounded S r T d a j k
lemma generalTypedStart_map (f:A→+*B)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(a:Fin 24→PA)(j:Fin ((r+4)+(r+2)+r)):
 kxMap f (generalTypedStart r T d a j)=generalTypedStart r T (f∘d) (portMap f∘a) j:=by
 simp [generalTypedStart,kxMap,Function.comp_def,generalStartCell_map]
lemma sourcePOL_grounded (S:Subring A):AllGrounded S (sourcePOL (A:=A)):=by
 intro x hx
 simp only [sourcePOL,List.mem_cons,List.not_mem_nil,or_false] at hx
 rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> change (_:A)∈S <;> norm_num
theorem sourceNormGeneral_grounded (S:Subring A)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA):
 AllGrounded S (sourceNormGeneral r T d u i q eu ei a):=by
 unfold sourceNormGeneral generalA generalB generalC
 apply atomNor_grounded
 · intro x hx; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx; exact generalTypedStart_grounded S r T d a _
 · intro x hx; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx; exact generalTypedStart_grounded S r T d a _
 · intro x hx; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx; exact generalTypedStart_grounded S r T d a _
 · exact sourcePOL_grounded S
theorem sourceNormGeneral_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:Fin 24→PA):
 (sourceNormGeneral r T d u i q eu ei a).map (atomMap f)=sourceNormGeneral r T (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (portMap f∘a):=by
 have h (n:Nat)(idx:Fin n→Fin ((r+4)+(r+2)+r)):AllGrounded S (List.ofFn fun j=>SourceAtom.kx (generalTypedStart r T d a (idx j))):=by
   intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact generalTypedStart_grounded S r T d a _
 unfold sourceNormGeneral generalA generalB generalC
 rw [atomNor_map f S hS d u i q eu ei hu hi heu hei _ _ _ _ (h _ _) (h _ _) (h _ _) (sourcePOL_grounded S)]
 simp only [List.map_ofFn,Function.comp_def,atomMap,generalTypedStart_map,sourcePOL,List.map_cons,List.map_nil,map_zero,map_neg,map_ofNat]
#print axioms sourceNormGeneral_tag1
#print axioms sourceNormGeneral_map
end AtlasD6SourceCell
