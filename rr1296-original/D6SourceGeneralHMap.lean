import D6SourceGeneralHLength
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6PortLocality D6FormalActualPorts
variable {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
lemma quadKx_grounded (S:Subring A)(a b c e:Int):GroundedKx S (quadKx (I:=I) a b c e):=fun j=>grounded_plain S _ (intCast_mem S _)
lemma quadKx_map (f:A→+*B)(a b c e:Int):kxMap f (quadKx (I:=I) a b c e)=quadKx a b c e:=by
 simp [quadKx,kxMap,Function.comp_def,map_intCast]
lemma sourceBlocks_grounded (S:Subring A)(j:Fin 9):AllGrounded S (sourceBlocks (I:=I) j):=by
 intro x hx
 fin_cases j
 · change x∈sourceBlock0 at hx
   simp only [sourceBlock0,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl <;> exact quadKx_grounded S _ _ _ _
 · change x∈sourceBlock1 at hx
   simp only [sourceBlock1,List.mem_cons,List.not_mem_nil,or_false] at hx
   subst x <;> exact quadKx_grounded S _ _ _ _
 · change x∈sourceBlock2 at hx
   simp only [sourceBlock2,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact quadKx_grounded S _ _ _ _
 · change x∈sourceBlock3 at hx
   simp only [sourceBlock3,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact quadKx_grounded S _ _ _ _
 · change x∈sourceBlock4 at hx
   simp only [sourceBlock4,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl <;> exact quadKx_grounded S _ _ _ _
 · change x∈sourceBlock5 at hx
   simp only [sourceBlock5,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl <;> exact quadKx_grounded S _ _ _ _
 · change x∈sourceBlock6 at hx
   simp only [sourceBlock6,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact cubKx_grounded S _ _ _
 · change x∈sourceH8 at hx
   simp only [sourceH8,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact cubKx_grounded S _ _ _
 · change x∈sourceH9 at hx
   simp only [sourceH9,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl <;> exact cubKx_grounded S _ _ _
lemma sourceBlocks_map (f:A→+*B)(j:Fin 9):(sourceBlocks (I:=I) j).map (atomMap f)=sourceBlocks j:=by
 fin_cases j <;> simp [sourceBlocks,sourceBlock0,sourceBlock1,sourceBlock2,sourceBlock3,sourceBlock4,sourceBlock5,sourceBlock6,sourceH8,sourceH9,scalarKx,atomMap,quadKx_map,cubKx_map]
lemma sourceHPow_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0)(a b:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b)(n:Nat):
 AllGrounded S (sourceHPow d u i q eu ei a b n):=by
 induction n with
 | zero=>exact ha
 | succ n ih=>exact atomPolyMul_grounded S d u i q eu ei _ b ih hb
lemma sourceHPow_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a b:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b)(n:Nat):
 (sourceHPow d u i q eu ei a b n).map (atomMap f)=sourceHPow (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (a.map (atomMap f)) (b.map (atomMap f)) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   change (atomPolyMul d u i q eu ei (sourceHPow d u i q eu ei a b n) b).map (atomMap f)=_
   rw [atomPolyMul_map f S hS d u i q eu ei hu hi heu hei _ _ (sourceHPow_grounded S d u i q eu ei a b ha hb n) hb,ih]
   rfl
lemma sourceHFold_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0)(exp:Fin 9→Nat)(L:List (Fin 9))(a:List AT)(ha:AllGrounded S a):
 AllGrounded S (L.foldl (fun h j=>sourceHPow d u i q eu ei h (sourceBlocks j) (exp j)) a):=by
 induction L generalizing a with
 | nil=>exact ha
 | cons j L ih=>exact ih _ (sourceHPow_grounded S d u i q eu ei a _ ha (sourceBlocks_grounded S j) (exp j))
lemma sourceHFold_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(exp:Fin 9→Nat)(L:List (Fin 9))(a:List AT)(ha:AllGrounded S a):
 (L.foldl (fun h j=>sourceHPow d u i q eu ei h (sourceBlocks j) (exp j)) a).map (atomMap f)=
 L.foldl (fun h j=>sourceHPow (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) h (sourceBlocks j) (exp j)) (a.map (atomMap f)):=by
 induction L generalizing a with
 | nil=>rfl
 | cons j L ih=>
   simp only [List.foldl_cons]
   rw [ih _ (sourceHPow_grounded S d u i q eu ei a _ ha (sourceBlocks_grounded S j) (exp j)),
     sourceHPow_map f S hS d u i q eu ei hu hi heu hei _ _ ha (sourceBlocks_grounded S j) (exp j),sourceBlocks_map]
theorem sourceHGeneral_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(exp:Fin 9→Nat):
 (sourceHGeneral d u i q eu ei exp).map (atomMap f)=sourceHGeneral (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) exp:=by
 unfold sourceHGeneral
 rw [sourceHFold_map f S hS d u i q eu ei hu hi heu hei exp _ _ (by intro x hx;simp at hx;subst x;exact cubKx_grounded S _ _ _)]
 simp [atomMap,cubKx_map]
#print axioms sourceHGeneral_map
end AtlasD6SourceCell
