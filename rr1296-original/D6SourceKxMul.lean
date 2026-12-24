import D6SourceKxLow
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
@[simp] lemma toPort_plain (a:A):toPort (.plain a: C0)=pConst a:=rfl
lemma mul_port (x y:C0):toPort (mul x y)=pMul (toPort x) (toPort y):=by cases x <;> cases y <;> simp [mul,toPort,pConst,pMul]
lemma add_port (d:I→A)(x y:C0):toPort (add d x y)=pAdd d (toPort x) (toPort y):=by cases x <;> cases y <;> simp [add,toPort,pConst,pAdd,flat,m]
lemma neg_port (x:C0):toPort (neg x)=pNeg (toPort x):=by cases x <;> simp [neg,toPort,pConst,pNeg]
def sub (d:I→A)(x y:C0):C0:=add d x (neg y)
lemma sub_port (d:I→A)(x y:C0):toPort (sub d x y)=pSub d (toPort x) (toPort y):=by rw [sub,add_port,neg_port,pSub]
def sourceCub (d:I→A)(a b:Fin 3→C0):Fin 3→C0:=
 ![add d (mul (a 0) (b 0)) (mul (.plain 2) (add d (mul (a 1) (b 2)) (mul (a 2) (b 1)))),
 add d (add d (mul (a 0) (b 1)) (mul (a 1) (b 0))) (mul (mul (.plain 2) (a 2)) (b 2)),
 add d (add d (mul (a 0) (b 2)) (mul (a 1) (b 1))) (mul (a 2) (b 0))]
lemma sourceCub_port (d:I→A)(a b:Fin 3→C0)(j:Fin 3):
 toPort (sourceCub d a b j)=kcub d (toPort∘a) (toPort∘b) j:=by
 fin_cases j <;> simp [sourceCub,kcub,add_port,mul_port,Function.comp_apply]
def sourceKxLowMul (d:I→A)(x y:Fin 6→C0)(j:Fin 6):C0:=
 let a:=fun i:Fin 3=>x ⟨i.val,by omega⟩
 let b:=fun i:Fin 3=>x ⟨i.val+3,by omega⟩
 let c:=fun i:Fin 3=>y ⟨i.val,by omega⟩
 let e:=fun i:Fin 3=>y ⟨i.val+3,by omega⟩
 if h:j.val<3 then sub d (sourceCub d a c ⟨j.val,h⟩) (sourceCub d b e ⟨j.val,h⟩)
 else add d (sourceCub d a e ⟨j.val-3,by omega⟩) (sourceCub d b c ⟨j.val-3,by omega⟩)
lemma sourceKxLowMul_port (d:I→A)(x y:Fin 6→C0)(j:Fin 6):
 toPort (sourceKxLowMul d x y j)=kxLowMul d (toPort∘x) (toPort∘y) j:=by
 unfold sourceKxLowMul kxLowMul
 split_ifs <;> simp only [sub_port,add_port,sourceCub_port,Function.comp_apply] <;> rfl
def cellPow (x:C0)(n:Nat):C0:=match n with
 |0=>.plain 1
 |n+1=>mul (cellPow x n) x
lemma cellPow_read (φ:A→+*K)(d:I→A)(x:C0)(n:Nat):
 value φ d (toPort (cellPow x n))=value φ d (toPort x)^n:=by
 induction n with
 | zero=>simp [cellPow,toPort,value_const]
 | succ n ih=>rw [cellPow,cell_mul_value,ih,pow_succ]
def sourceErrorCell (d:I→A)(u i eu ei:C0)(U J:Nat):C0:=
 let t:=if U≥3 then mul eu (cellPow i J) else .plain 0
 let a:=if J≥2 then add d t (mul ei (.plain (if U≥3 then 2 else 1))) else t
 if U≥3 ∨ J≥2 then mul a (cellPow u (U%3)) else a
lemma sourceErrorCell_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i eu ei:C0)(U J:Nat):
 value φ d (toPort (sourceErrorCell d u i eu ei U J))=value φ d (kxErrorCell d (toPort u) (toPort i) (toPort eu) (toPort ei) U J):=by
 by_cases hu:U≥3 <;> by_cases hj:J≥2 <;>
  simp [sourceErrorCell,kxErrorCell,hu,hj,cell_add_value φ d hd,cell_mul_value,cellPow_read,value_add φ d _ _ hd,value_mul,sourcePow_value,value_const]
def sourceErrorTerm (x y z:C0):C0:=
 if truthful x && truthful y && truthful z then mul (mul x y) z else .plain 0
lemma sourceErrorTerm_read (φ:A→+*K)(d:I→A)(x y z:C0):
 value φ d (toPort (sourceErrorTerm x y z))=value φ d (toPort x)*value φ d (toPort y)*value φ d (toPort z):=by
 unfold sourceErrorTerm
 cases hx:truthful x
 · rw [false_value φ d x hx];simp [hx,toPort,value_const]
 · cases hy:truthful y
   · rw [false_value φ d y hy];simp [hx,hy,toPort,value_const]
   · cases hz:truthful z
     · rw [false_value φ d z hz];simp [hx,hy,hz,toPort,value_const]
     · simp [hx,hy,hz,cell_mul_value]
def sourceErrorList (d:I→A)(u i eu ei:C0)(x y:Fin 6→C0):List C0:=
 (List.ofFn fun a:Fin 6=>List.ofFn fun b:Fin 6=>
   sourceErrorTerm (x a) (y b) (sourceErrorCell d u i eu ei (a.val%3+b.val%3) (a.val/3+b.val/3))).flatten
def sourceKxErrorProduct (d:I→A)(u i q eu ei:C0)(x y:Fin 6→C0)(xe ye:C0):C0:=
 let h:=add d (mul xe (sourceKxVal d u i q y ye)) (mul (sourceKxLow d u i x) ye)
 (sourceErrorList d u i eu ei x y).foldl (add d) h
theorem sourceKxErrorProduct_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:C0)(x y:Fin 6→C0)(xe ye:C0):
 value φ d (toPort (sourceKxErrorProduct d u i q eu ei x y xe ye))=
 value φ d (kxErrorProduct d (toPort u) (toPort i) (toPort q) (toPort eu) (toPort ei) ⟨toPort∘x,toPort xe⟩ ⟨toPort∘y,toPort ye⟩):=by
 unfold sourceKxErrorProduct kxErrorProduct
 dsimp only
 rw [cellFold_read φ d hd,D6LiteralTapes.fold_left_value φ d hd,cell_add_value φ d hd,cell_mul_value,cell_mul_value,sourceKxVal_read φ d hd,sourceKxLow_read φ d hd u i x xe,value_add φ d _ _ hd,value_mul,value_mul]
 congr 1
 simp only [sourceErrorList,kxErrorList,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,Function.comp_apply]
 apply Finset.sum_congr rfl
 intro a _
 apply Finset.sum_congr rfl
 intro b _
 rw [sourceErrorTerm_read,sourceErrorCell_read φ d hd]
 by_cases h:3≤a.val%3+b.val%3 ∨ 2≤a.val/3+b.val/3
 · simp [h,value_mul]
 · have hu:¬3≤a.val%3+b.val%3:=fun t=>h (Or.inl t)
   have hi:¬2≤a.val/3+b.val/3:=fun t=>h (Or.inr t)
   simp [h,kxErrorCell,hu,hi,value_const]
#print axioms sourceKxLowMul_port
#print axioms sourceKxErrorProduct_read
end AtlasD6SourceCell