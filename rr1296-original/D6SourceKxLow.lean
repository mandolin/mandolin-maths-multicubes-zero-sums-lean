import D6SourceCell
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
def cellSum (d:I→A)(L:List C0):C0:=L.foldl (add d) (.plain 0)
lemma cellFold_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(L:List C0)(x:C0):
 value φ d (toPort (L.foldl (add d) x))=value φ d (toPort x)+(L.map (fun y=>value φ d (toPort y))).sum:=by
 induction L generalizing x with
 | nil=>simp
 | cons a L ih=>simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,cell_add_value φ d hd,add_assoc]
lemma cellSum_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(L:List C0):
 value φ d (toPort (cellSum d L))=(L.map (fun y=>value φ d (toPort y))).sum:=by
 unfold cellSum
 rw [cellFold_read φ d hd]
 simp [toPort,value_const]
def sourceLeftTerm (x y:C0):C0:=if truthful x then mul x y else .plain 0
lemma sourceLeftTerm_read (φ:A→+*K)(d:I→A)(x y:C0):
 value φ d (toPort (sourceLeftTerm x y))=value φ d (toPort x)*value φ d (toPort y):=by
 unfold sourceLeftTerm
 cases h:truthful x
 · rw [false_value φ d x h];simp [h,toPort,value_const]
 · simp [h,cell_mul_value]
def sourceMono (u i:C0)(j:Fin 6):C0:=
 if j.val=0 then .plain 1 else if j.val=1 then u else if j.val=2 then mul u u
 else if j.val=3 then i else if j.val=4 then mul i u else mul (mul i u) u
lemma sourceMono_read (φ:A→+*K)(d:I→A)(u i:C0)(j:Fin 6):
 value φ d (toPort (sourceMono u i j))=value φ d (kxMono (toPort u) (toPort i) j):=by
 fin_cases j <;> norm_num [sourceMono,kxMono,cell_mul_value,value_mul] <;> rfl 
def sourceKxLow (d:I→A)(u i:C0)(c:Fin 6→C0):C0:=
 cellSum d (List.ofFn fun j:Fin 6=>sourceLeftTerm (c j) (sourceMono u i j))
theorem sourceKxLow_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i:C0)(c:Fin 6→C0)(e:C0):
 value φ d (toPort (sourceKxLow d u i c))=
 value φ d (kxLow d (toPort u) (toPort i) ⟨fun j=>toPort (c j),toPort e⟩):=by
 unfold sourceKxLow kxLow
 rw [cellSum_read φ d hd,List.map_ofFn,List.sum_ofFn,sourceDot_value φ d hd]
 simp [Function.comp_apply,sourceLeftTerm_read,sourceMono_read,dotProduct]
def sourceKxVal (d:I→A)(u i q:C0)(c:Fin 6→C0)(e:C0):C0:=
 add d (sourceKxLow d u i c) (mul q e)
theorem sourceKxVal_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q:C0)(c:Fin 6→C0)(e:C0):
 value φ d (toPort (sourceKxVal d u i q c e))=value φ d (kxVal d (toPort u) (toPort i) (toPort q) ⟨fun j=>toPort (c j),toPort e⟩):=by
 rw [sourceKxVal,cell_add_value φ d hd,cell_mul_value,sourceKxLow_read φ d hd u i c e,kxVal,value_add φ d _ _ hd,value_mul]
#print axioms sourceKxLow_read
#print axioms sourceKxVal_read
end AtlasD6SourceCell