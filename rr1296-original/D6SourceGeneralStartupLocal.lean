import D6SourceGeneralStage
import D6SourceNLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts D6Tag1FixedDV
variable {A:Type*}[CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
local notation "AT" => SourceAtom (Fin 364) A
lemma sourceHPow_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei) {a b:(Fin 364→A)→List AT}(ha:LocalAtomList S a)(hb:LocalAtomList S b)(n:Nat):
 LocalAtomList S (fun d=>sourceHPow d (u d) (i d) (q d) (eu d) (ei d) (a d) (b d) n):=by
 induction n with
 | zero=>exact ha
 | succ n ih=>exact localPolyMul hu hi hq heu hei ih hb
lemma sourceHFold_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei) (exp:Fin 9→Nat)(l:List (Fin 9)){a:(Fin 364→A)→List AT}(ha:LocalAtomList S a):
 LocalAtomList S (fun d=>l.foldl (fun h j=>sourceHPow d (u d) (i d) (q d) (eu d) (ei d) h (sourceBlocks j) (exp j)) (a d)):=by
 induction l generalizing a with
 | nil=>exact ha
 | cons j l ih=>
   apply ih
   exact sourceHPow_local hu hi hq heu hei ha (localList_plain S _ (sourceBlocks_plain j)) (exp j)
theorem sourceHGeneral_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei) (exp:Fin 9→Nat):
 LocalAtomList S (fun d=>sourceHGeneral d (u d) (i d) (q d) (eu d) (ei d) exp):=by
 unfold sourceHGeneral
 apply sourceHFold_local hu hi hq heu hei
 apply localList_plain
 intro x hx; simp at hx;subst x;exact cubKx_plain _ _ _
lemma generalTypedStart_local {S:Fin 364→Prop} (r:Nat)(T:LabelBasis r){a:(Fin 364→A)→Fin 24→PA}(ha:∀j,Local S (fun d=>a d j))(j:Fin ((r+4)+(r+2)+r)):
 KxLocal S (fun d=>generalTypedStart r T d (a d) j):=by
 refine ⟨?_,localCell_plain S 0⟩
 intro k
 unfold generalTypedStart generalStartCell
 exact localCell_finSum _ (fun c=>startCellTerm_local (ha c) _)
theorem sourceNormGeneral_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei) (r:Nat)(T:LabelBasis r){a:(Fin 364→A)→Fin 24→PA}(ha:∀j,Local S (fun d=>a d j)):
 LocalAtomList S (fun d=>sourceNormGeneral r T d (u d) (i d) (q d) (eu d) (ei d) (a d)):=by
 unfold sourceNormGeneral generalA generalB generalC
 apply localAtomNor hu hi hq heu hei
 · exact localList_ofFn (fun _=>localAtom_kx (generalTypedStart_local r T ha _))
 · exact localList_ofFn (fun _=>localAtom_kx (generalTypedStart_local r T ha _))
 · exact localList_ofFn (fun _=>localAtom_kx (generalTypedStart_local r T ha _))
 · apply localList_plain
   intro x hx
   simp only [sourcePOL,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
theorem sourceGeneralStartupH_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei) (m:Nat)(exp:Fin 9→Nat)(k:Fin (m+1)):
 Local S (fun d=>sourceGeneralStartupH m exp d (u d) (i d) (q d) (eu d) (ei d) k):=by
 have hK:KxLocal S (fun d=>sourceGeneralHcoeff exp d (u d) (i d) (q d) (eu d) (ei d) k.val):=by
   unfold sourceGeneralHcoeff
   exact localAtom_asKx ((sourceHGeneral_local hu hi hq heu hei exp).2 k.val)
 unfold sourceGeneralStartupH readKxPort
 apply localCell_port
 exact localCell_val hu hi hq hK.2 _ hK.1
theorem sourceGeneralStartupG_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei) (m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r){a:(Fin 364→A)→Fin 24→PA}(ha:∀j,Local S (fun d=>a d j))(k:Fin 28):
 Local S (fun d=>sourceGeneralStartupG m r exp T d (u d) (i d) (q d) (eu d) (ei d) (a d) k):=by
 have hK:KxLocal S (fun d=>sourceGeneralDV m r exp T d (u d) (i d) (q d) (eu d) (ei d) (a d) (m+k.val)):=by
   unfold sourceGeneralDV
   apply sourceDV_local hu hi hq heu hei
   · intro j
     unfold sourceGeneralHcoeff
     exact localAtom_asKx ((sourceHGeneral_local hu hi hq heu hei exp).2 j)
   · intro j
     unfold sourceGeneralNcoeff
     exact localAtom_asKx ((sourceNormGeneral_local hu hi hq heu hei r T ha).2 j)
 unfold sourceGeneralStartupG readKxPort
 apply localCell_port
 exact localCell_val hu hi hq hK.2 _ hK.1
#print axioms sourceGeneralStartupH_local
#print axioms sourceGeneralStartupG_local
end AtlasD6SourceCell