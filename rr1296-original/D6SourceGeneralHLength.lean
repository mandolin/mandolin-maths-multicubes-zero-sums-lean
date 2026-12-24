import D6SourceGeneralH
set_option linter.all false
namespace AtlasD6SourceCell
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def sourceBlockDegree (j:Fin 9):Nat:=![3,0,6,6,1,2,4,4,1] j
lemma sourceBlock_length (j:Fin 9):(sourceBlocks (I:=I) (A:=A) j).length=sourceBlockDegree j+1:=by
 fin_cases j <;> rfl
lemma atomPolyMul_length (d:I→A)(u i q eu ei:C0)(a b:List AT):
 (atomPolyMul d u i q eu ei a b).length=a.length+b.length-1:=by simp [atomPolyMul]
lemma sourceHPow_length (d:I→A)(u i q eu ei:C0)(a b:List AT)(h:0<b.length)(n:Nat):
 (sourceHPow d u i q eu ei a b n).length=a.length+n*(b.length-1):=by
 induction n with
 | zero=>simp [sourceHPow]
 | succ n ih=>
   change (atomPolyMul d u i q eu ei (sourceHPow d u i q eu ei a b n) b).length=_
   rw [atomPolyMul_length,ih, Nat.succ_mul]
   omega
lemma sourceHFold_length (d:I→A)(u i q eu ei:C0)(exp:Fin 9→Nat)(L:List (Fin 9))(a:List AT):
 (L.foldl (fun h j=>sourceHPow d u i q eu ei h (sourceBlocks j) (exp j)) a).length=
 a.length+(L.map (fun j=>exp j*sourceBlockDegree j)).sum:=by
 induction L generalizing a with
 | nil=>simp
 | cons j L ih=>
   simp only [List.foldl_cons,List.map_cons,List.sum_cons]
   rw [ih,sourceHPow_length d u i q eu ei a (sourceBlocks j) (by rw [sourceBlock_length];omega),sourceBlock_length]
   simp only [Nat.add_sub_cancel]
   omega
theorem sourceHGeneral_length (d:I→A)(u i q eu ei:C0)(exp:Fin 9→Nat):
 (sourceHGeneral d u i q eu ei exp).length=1+((List.finRange 9).map (fun j=>exp j*sourceBlockDegree j)).sum:=by
 unfold sourceHGeneral
 rw [sourceHFold_length]
 rfl
#print axioms sourceHGeneral_length
end AtlasD6SourceCell
