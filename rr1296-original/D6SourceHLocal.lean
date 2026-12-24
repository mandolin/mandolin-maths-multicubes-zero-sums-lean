import D6SourcePolyLocal
import D6SourceStageMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def AtomPlain (x:AT):Prop:=
 match x with
 | .scalar _=>True
 | .kx k=>(∀j,∃a,k.c j=.plain a) ∧ ∃a,k.e=.plain a
lemma atomPlain_local (S:I→Prop)(x:AT)(h:AtomPlain x):AtomLocal S (fun _=>x):=by
 cases x with
 | scalar a=>exact localAtom_scalar (fun _ _ _=>rfl)
 | kx k=>
   apply localAtom_kx
   refine ⟨?_,?_⟩
   · intro j
     obtain ⟨a,ha⟩:=h.1 j
     dsimp only
     rw [ha]
     exact localCell_plain S a
   · obtain ⟨a,ha⟩:=h.2
     dsimp only
     rw [ha]
     exact localCell_plain S a
lemma localList_plain (S:I→Prop)(L:List AT)(h:∀x∈L,AtomPlain x):LocalAtomList S (fun _=>L):=by
 refine ⟨⟨L.length,fun _=>rfl⟩,?_⟩
 intro k
 apply atomPlain_local
 unfold atOrZero
 by_cases hk:k<L.length
 · rw [List.getElem?_eq_getElem hk,Option.getD_some]
   exact h _ (List.getElem_mem hk)
 · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk),Option.getD_none]
   trivial
lemma cubKx_plain (a b c:Int):AtomPlain (.kx (cubKx (I:=I) (A:=A) a b c)):=by
 exact ⟨fun j=>⟨_,rfl⟩,⟨_,rfl⟩⟩
lemma sourceH0_local {S:I→Prop}{u i q eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei):
 LocalAtomList S (fun d=>sourceH0 d (u d) (i d) (q d) (eu d) (ei d)):=by
 unfold sourceH0
 apply localPolyMul hu hi hq heu hei
 · apply localPolyMul hu hi hq heu hei
   · apply localPolyMul hu hi hq heu hei
     · apply localList_plain
       intro x hx; simp at hx;subst x;exact cubKx_plain _ _ _
     · apply localList_plain
       intro x hx
       simp only [sourceH8,List.mem_cons,List.not_mem_nil,or_false] at hx
       rcases hx with rfl|rfl|rfl|rfl|rfl <;>exact cubKx_plain _ _ _
   · apply localList_plain
     intro x hx
     simp only [sourceH9,List.mem_cons,List.not_mem_nil,or_false] at hx
     rcases hx with rfl|rfl <;>exact cubKx_plain _ _ _
 · apply localList_plain
   intro x hx
   simp only [sourceH9,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl <;>exact cubKx_plain _ _ _
theorem sourceStartupH_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→Cell (Fin 364) A}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)(k:Fin 7):
 Local S (fun d=>sourceStartupH d (u d) (i d) (q d) (eu d) (ei d) k):=by
 have hK:KxLocal S (fun d=>sourceHcoeff d (u d) (i d) (q d) (eu d) (ei d) k.val):=by
   unfold sourceHcoeff
   exact localAtom_asKx ((sourceH0_local hu hi hq heu hei).2 k.val)
 unfold sourceStartupH readKxPort
 apply localCell_port
 exact localCell_val hu hi hq hK.2 _ hK.1
#print axioms sourceStartupH_local
end AtlasD6SourceCell
