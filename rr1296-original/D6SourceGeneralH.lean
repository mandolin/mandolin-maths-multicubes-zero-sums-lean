import D6SourceHLocal
set_option linter.all false
namespace AtlasD6SourceCell
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def quadKx (a b c e:Int):SourceKx I A:=⟨fun j=>.plain (![a,b,c,e,0,0] j:A),.plain 0⟩
def scalarKx (a:Int):AT:=.kx (quadKx a 0 0 0)
def sourceBlock0:List AT:=[scalarKx 0,scalarKx 0,scalarKx 0,scalarKx 1]
def sourceBlock1:List AT:=[scalarKx 1]
def sourceBlock2:List AT:=[scalarKx 64,scalarKx 0,scalarKx 0,scalarKx 0,scalarKx 0,scalarKx 0,scalarKx 1]
def sourceBlock3:List AT:=[scalarKx (-64),scalarKx 0,scalarKx 0,.kx (quadKx 0 0 0 16),scalarKx 0,scalarKx 0,scalarKx 1]
def sourceBlock4:List AT:=[scalarKx 2,scalarKx 1]
def sourceBlock5:List AT:=[scalarKx 4,scalarKx 2,scalarKx 1]
def sourceBlock6:List AT:=[.kx (cubKx 0 0 8),.kx (cubKx 8 8 4),.kx (cubKx 8 4 2),.kx (cubKx 0 2 2),.kx (cubKx 1 0 0)]
def sourceBlocks (j:Fin 9):List AT:=![sourceBlock0,sourceBlock1,sourceBlock2,sourceBlock3,sourceBlock4,sourceBlock5,sourceBlock6,sourceH8,sourceH9] j
def sourceHPow (d:I→A)(u i q eu ei:C0)(a b:List AT)(n:Nat):List AT:=
 Nat.rec a (fun _ h=>atomPolyMul d u i q eu ei h b) n
def sourceHGeneral (d:I→A)(u i q eu ei:C0)(exp:Fin 9→Nat):List AT:=
 (List.finRange 9).foldl (fun h j=>sourceHPow d u i q eu ei h (sourceBlocks j) (exp j)) [.kx (cubKx 1 0 0)]
def tag1Exp:Fin 9→Nat:=![0,0,0,0,0,0,0,1,2]
theorem sourceHGeneral_tag1 (d:I→A)(u i q eu ei:C0):
 sourceHGeneral d u i q eu ei tag1Exp=sourceH0 d u i q eu ei:=rfl
lemma quadKx_plain (a b c e:Int):AtomPlain (.kx (quadKx (I:=I) (A:=A) a b c e)):=
 ⟨fun j=>⟨_,rfl⟩,⟨_,rfl⟩⟩
theorem sourceBlocks_plain (j:Fin 9)(x:AT)(hx:x∈sourceBlocks j):AtomPlain x:=by
 fin_cases j
 · change x∈sourceBlock0 at hx
   simp only [sourceBlock0,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl <;> first | exact quadKx_plain _ _ _ _
 · change x∈sourceBlock1 at hx
   simp only [sourceBlock1,List.mem_cons,List.not_mem_nil,or_false] at hx
   subst x <;> first | exact quadKx_plain _ _ _ _
 · change x∈sourceBlock2 at hx
   simp only [sourceBlock2,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact quadKx_plain _ _ _ _
 · change x∈sourceBlock3 at hx
   simp only [sourceBlock3,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact quadKx_plain _ _ _ _
 · change x∈sourceBlock4 at hx
   simp only [sourceBlock4,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl <;> first | exact quadKx_plain _ _ _ _
 · change x∈sourceBlock5 at hx
   simp only [sourceBlock5,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl <;> first | exact quadKx_plain _ _ _ _
 · change x∈sourceBlock6 at hx
   simp only [sourceBlock6,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact cubKx_plain _ _ _
 · change x∈sourceH8 at hx
   simp only [sourceH8,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact cubKx_plain _ _ _
 · change x∈sourceH9 at hx
   simp only [sourceH9,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl <;> first | exact cubKx_plain _ _ _
#print axioms sourceHGeneral_tag1
#print axioms sourceBlocks_plain
end AtlasD6SourceCell
