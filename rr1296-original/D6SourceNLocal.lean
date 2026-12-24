import D6SourceNorLocal
import D6SourceSupportActual
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts D6Tag1FixedDV
variable {A:Type*}[CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "KP" => SourceKx (Fin 364) A
local notation "PA" => Port (Fin 364) A
local notation "AT" => SourceAtom (Fin 364) A
lemma startCellTerm_local {S:Fin 364→Prop}{a:(Fin 364→A)→PA}(ha:Local S a)(t:Int):
 CellLocal S (fun d=>startCellTerm t (a d)):=by
 unfold startCellTerm
 by_cases h:t=0
 · simpa only [if_pos h] using localCell_plain (A:=A) S 0
 · simpa only [if_neg h] using port_to_localCell (mul_local (const_local S (t:A)) ha)
lemma typedStart_local {S:Fin 364→Prop}{a:(Fin 364→A)→Fin 24→PA}(ha:∀j,Local S (fun d=>a d j))(r:Fin 30):
 KxLocal S (fun d=>typedStart d (a d) r):=by
 refine ⟨?_,localCell_plain S 0⟩
 intro j
 unfold typedStart sourceStartCoeff
 exact localCell_finSum _ (fun k=>startCellTerm_local (ha k) _)
theorem sourceNorm0_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {a:(Fin 364→A)→Fin 24→PA}(ha:∀j,Local S (fun d=>a d j)):
 LocalAtomList S (fun d=>sourceNorm0 d (u d) (i d) (q d) (eu d) (ei d) (a d)):=by
 unfold sourceNorm0
 apply localAtomNor hu hi hq heu hei
 · exact localList_ofFn (fun _=>localAtom_kx (typedStart_local ha _))
 · exact localList_ofFn (fun _=>localAtom_kx (typedStart_local ha _))
 · exact localList_ofFn (fun _=>localAtom_kx (typedStart_local ha _))
 · apply localList_plain
   intro x hx
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
theorem sourceDV_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {D T:(Fin 364→A)→Nat→KP}(hD:∀j,KxLocal S (fun d=>D d j))(hT:∀j,KxLocal S (fun d=>T d j))(m n k:Nat):
 KxLocal S (fun d=>sourceKxDV d (u d) (i d) (q d) (eu d) (ei d) (D d) (T d) m n k):=by
 unfold sourceKxDV
 induction n generalizing T with
 | zero=>exact hT k
 | succ j ih=>
   simp only [dv]
   apply ih
   intro l
   unfold row
   split
   · exact localKx_sub (hT l) (localKx_mul hu hi hq heu hei (hD _) (hT _))
   · exact hT l
theorem sourceStartupDV_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {a:(Fin 364→A)→Fin 24→PA}(ha:∀j,Local S (fun d=>a d j))(k:Nat):
 KxLocal S (fun d=>sourceStartupDV d (u d) (i d) (q d) (eu d) (ei d) (a d) k):=by
 unfold sourceStartupDV
 apply sourceDV_local hu hi hq heu hei
 · intro j
   unfold sourceHcoeff
   exact localAtom_asKx ((sourceH0_local hu hi hq heu hei).2 j)
 · intro j
   unfold sourceNcoeff
   exact localAtom_asKx ((sourceNorm0_local hu hi hq heu hei ha).2 j)
theorem sourceStartupG_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {a:(Fin 364→A)→Fin 24→PA}(ha:∀j,Local S (fun d=>a d j))(k:Fin 28):
 Local S (fun d=>sourceStartupG d (u d) (i d) (q d) (eu d) (ei d) (a d) k):=by
 have hK:=sourceStartupDV_local hu hi hq heu hei ha (6+k.val)
 unfold sourceStartupG readKxPort
 apply localCell_port
 exact localCell_val hu hi hq hK.2 _ hK.1
#print axioms sourceStartupG_local
end AtlasD6SourceCell
