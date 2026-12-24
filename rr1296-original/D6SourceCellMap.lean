import D6SourceNormTag
import D6CleanPortMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap D6FormalActualPorts
variable {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
def cellMap (f:A→+*B):Cell I A→Cell I B
 | .plain x=>.plain (f x)
 | .localized x=>.localized (portMap f x)
@[simp] lemma cellMap_plain (f:A→+*B)(x:A):cellMap f (.plain x:Cell I A)=.plain (f x):=rfl
theorem cellMap_port (f:A→+*B)(x:Cell I A):
 toPort (cellMap f x)=portMap f (toPort x):=by cases x<;>rfl
theorem cellMap_add (f:A→+*B)(d:I→A)(x y:Cell I A):
 cellMap f (add d x y)=add (f∘d) (cellMap f x) (cellMap f y):=by
 cases x <;> cases y <;> simp [cellMap,add,toPort,add_map,map_add,const_map]
theorem cellMap_mul (f:A→+*B)(x y:Cell I A):
 cellMap f (mul x y)=mul (cellMap f x) (cellMap f y):=by
 cases x <;> cases y <;> simp [cellMap,mul,toPort,mul_map,map_mul,const_map]
theorem cellMap_neg (f:A→+*B)(x:Cell I A):
 cellMap f (neg x)=neg (cellMap f x):=by cases x<;>simp [cellMap,neg,neg_map,map_neg]
theorem cellMap_fold (f:A→+*B)(d:I→A)(L:List (Cell I A))(x:Cell I A):
 cellMap f (L.foldl (add d) x)=(L.map (cellMap f)).foldl (add (f∘d)) (cellMap f x):=by
 induction L generalizing x with
 | nil=>rfl
 | cons a L ih=>simp only [List.foldl_cons,List.map_cons,ih,cellMap_add]
def Grounded (S:Subring A):Cell I A→Prop
 | .plain a=>a∈S
 | .localized _=>True
lemma grounded_plain (S:Subring A)(a:A)(h:a∈S):Grounded S (.plain a:Cell I A):=h
lemma grounded_local (S:Subring A)(p:Port I A):Grounded S (.localized p):=trivial
lemma grounded_add (S:Subring A)(d:I→A)(x y:Cell I A)(hx:Grounded S x)(hy:Grounded S y):Grounded S (add d x y):=by
 cases x <;> cases y <;> simp_all [Grounded,add]
 exact S.add_mem hx hy
lemma grounded_mul (S:Subring A)(x y:Cell I A)(hx:Grounded S x)(hy:Grounded S y):Grounded S (mul x y):=by
 cases x <;> cases y <;> simp_all [Grounded,mul]
 exact S.mul_mem hx hy
lemma grounded_neg (S:Subring A)(x:Cell I A)(hx:Grounded S x):Grounded S (neg x):=by
 cases x<;>simp_all [Grounded,neg]
theorem cellMap_truthful (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(x:Cell I A)(hx:Grounded S x):
 truthful (cellMap f x)=truthful x:=by
 cases x with
 | localized=>rfl
 | plain a=>
   have h:a∈S:=hx
   have e:f a=0↔a=0:=⟨hS a h,fun he=>by simp [he]⟩
   simp [cellMap,truthful,e]
theorem cellMap_leftTerm (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(x y:Cell I A)(hx:Grounded S x):
 cellMap f (sourceLeftTerm x y)=sourceLeftTerm (cellMap f x) (cellMap f y):=by
 unfold sourceLeftTerm
 rw [cellMap_truthful f S hS x hx]
 cases h:truthful x<;>simp [h,cellMap_mul]
theorem cellMap_rightTerm (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(x y:Cell I A)(hy:Grounded S y):
 cellMap f (sourceRightTerm x y)=sourceRightTerm (cellMap f x) (cellMap f y):=by
 unfold sourceRightTerm
 rw [cellMap_truthful f S hS y hy]
 cases h:truthful y<;>simp [h,cellMap_mul]
theorem cellMap_mono (f:A→+*B)(u i:Cell I A)(j:Fin 6):
 cellMap f (sourceMono u i j)=sourceMono (cellMap f u) (cellMap f i) j:=by
 fin_cases j<;>norm_num [sourceMono,cellMap_mul]
theorem cellMap_low (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i:Cell I A)(c:Fin 6→Cell I A)(hc:∀j,Grounded S (c j)):
 cellMap f (sourceKxLow d u i c)=sourceKxLow (f∘d) (cellMap f u) (cellMap f i) (cellMap f∘c):=by
 unfold sourceKxLow cellSum
 rw [cellMap_fold,List.map_ofFn]
 simp only [cellMap_plain,map_zero,Function.comp_def,cellMap_leftTerm f S hS _ _ (hc _),cellMap_mono]
theorem cellMap_val (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q:Cell I A)(c:Fin 6→Cell I A)(e:Cell I A)(hc:∀j,Grounded S (c j)):
 cellMap f (sourceKxVal d u i q c e)=sourceKxVal (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f∘c) (cellMap f e):=by
 rw [sourceKxVal,cellMap_add,cellMap_mul,cellMap_low f S hS _ _ _ _ hc]
 rfl
#print axioms cellMap_low
#print axioms cellMap_val
end AtlasD6SourceCell