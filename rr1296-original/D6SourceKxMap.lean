import D6SourceCellMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap D6FormalActualPorts
variable {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell I A
lemma cellMap_sub (f:A→+*B)(d:I→A)(x y:C0):cellMap f (sub d x y)=sub (f∘d) (cellMap f x) (cellMap f y):=by rw [sub,cellMap_add,cellMap_neg,sub]
lemma cellMap_cub (f:A→+*B)(d:I→A)(x y:Fin 3→C0)(j:Fin 3):
 cellMap f (sourceCub d x y j)=sourceCub (f∘d) (cellMap f∘x) (cellMap f∘y) j:=by
 fin_cases j <;> simp [sourceCub,cellMap_add,cellMap_mul,Function.comp_def,map_ofNat]
lemma cellMap_lowMul (f:A→+*B)(d:I→A)(x y:Fin 6→C0)(j:Fin 6):
 cellMap f (sourceKxLowMul d x y j)=sourceKxLowMul (f∘d) (cellMap f∘x) (cellMap f∘y) j:=by
 unfold sourceKxLowMul
 split_ifs <;> simp only [cellMap_sub,cellMap_add,cellMap_cub,Function.comp_apply] <;> rfl
lemma cellMap_pow (f:A→+*B)(x:C0)(n:Nat):cellMap f (cellPow x n)=cellPow (cellMap f x) n:=by
 induction n with
 | zero=>simp [cellPow]
 | succ n ih=>rw [cellPow,cellMap_mul,ih,cellPow]
lemma grounded_pow (S:Subring A)(x:C0)(hx:Grounded S x)(n:Nat):Grounded S (cellPow x n):=by
 induction n with
 | zero=>exact grounded_plain S 1 S.one_mem
 | succ n ih=>exact grounded_mul S _ _ ih hx
lemma grounded_errorCell (S:Subring A)(d:I→A)(u i eu ei:C0)(hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(U J:Nat):
 Grounded S (sourceErrorCell d u i eu ei U J):=by
 by_cases hU:U≥3 <;> by_cases hJ:J≥2
 · simpa only [sourceErrorCell,if_pos hU,if_pos hJ,if_pos (Or.inl hU:U≥3∨J≥2)] using grounded_mul S _ _ (grounded_add S d _ _ (grounded_mul S _ _ heu (grounded_pow S i hi J)) (grounded_mul S _ _ hei (grounded_plain S 2 (by norm_num)))) (grounded_pow S u hu (U%3))
 · simpa only [sourceErrorCell,if_pos hU,if_neg hJ,if_pos (Or.inl hU:U≥3∨J≥2)] using grounded_mul S _ _ (grounded_mul S _ _ heu (grounded_pow S i hi J)) (grounded_pow S u hu (U%3))
 · simpa only [sourceErrorCell,if_neg hU,if_pos hJ,if_pos (Or.inr hJ:U≥3∨J≥2)] using grounded_mul S _ _ (grounded_add S d _ _ (grounded_plain S 0 S.zero_mem) (grounded_mul S _ _ hei (grounded_plain S 1 S.one_mem))) (grounded_pow S u hu (U%3))
 · simpa only [sourceErrorCell,if_neg hU,if_neg hJ,if_neg (show ¬(U≥3∨J≥2) from fun h=>h.elim hU hJ)] using (grounded_plain (I:=I) S 0 S.zero_mem)
lemma cellMap_errorCell (f:A→+*B)(d:I→A)(u i eu ei:C0)(U J:Nat):
 cellMap f (sourceErrorCell d u i eu ei U J)=sourceErrorCell (f∘d) (cellMap f u) (cellMap f i) (cellMap f eu) (cellMap f ei) U J:=by
 by_cases hU:U≥3 <;> by_cases hJ:J≥2 <;> simp [sourceErrorCell,hU,hJ,cellMap_mul,cellMap_add,cellMap_pow,map_ofNat]
lemma cellMap_errorTerm (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(x y z:C0)(hx:Grounded S x)(hy:Grounded S y)(hz:Grounded S z):
 cellMap f (sourceErrorTerm x y z)=sourceErrorTerm (cellMap f x) (cellMap f y) (cellMap f z):=by
 unfold sourceErrorTerm
 rw [cellMap_truthful f S hS x hx,cellMap_truthful f S hS y hy,cellMap_truthful f S hS z hz]
 cases h:(truthful x&&truthful y&&truthful z) <;> simp [h,cellMap_mul]
lemma cellMap_errorList (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)
 (x y:Fin 6→C0)(hx:∀j,Grounded S (x j))(hy:∀j,Grounded S (y j)):
 (sourceErrorList d u i eu ei x y).map (cellMap f)=
 sourceErrorList (f∘d) (cellMap f u) (cellMap f i) (cellMap f eu) (cellMap f ei) (cellMap f∘x) (cellMap f∘y):=by
 simp only [sourceErrorList,List.map_flatten,List.map_ofFn,Function.comp_def,cellMap_errorTerm f S hS _ _ _ (hx _) (hy _) (grounded_errorCell S d u i eu ei hu hi heu hei _ _),cellMap_errorCell]
theorem cellMap_errorProduct (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)
 (x y:Fin 6→C0)(xe ye:C0)(hx:∀j,Grounded S (x j))(hy:∀j,Grounded S (y j)):
 cellMap f (sourceKxErrorProduct d u i q eu ei x y xe ye)=
 sourceKxErrorProduct (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (cellMap f∘x) (cellMap f∘y) (cellMap f xe) (cellMap f ye):=by
 unfold sourceKxErrorProduct
 rw [cellMap_fold,cellMap_errorList f S hS d u i eu ei hu hi heu hei x y hx hy]
 simp only [cellMap_add,cellMap_mul,cellMap_val f S hS d u i q y ye hy,cellMap_low f S hS d u i x hx]
def kxMap (f:A→+*B)(x:SourceKx I A):SourceKx I B:=⟨cellMap f∘x.c,cellMap f x.e⟩
theorem kxMap_mul (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(x y:SourceKx I A)
 (hx:∀j,Grounded S (x.c j))(hy:∀j,Grounded S (y.c j)):
 kxMap f (sourceKxMul d u i q eu ei x y)=sourceKxMul (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (kxMap f x) (kxMap f y):=by
 have hc:cellMap f∘sourceKxLowMul d x.c y.c=sourceKxLowMul (f∘d) (cellMap f∘x.c) (cellMap f∘y.c):=funext (cellMap_lowMul f d x.c y.c)
 simp only [kxMap,sourceKxMul,hc,cellMap_errorProduct f S hS d u i q eu ei hu hi heu hei x.c y.c x.e y.e hx hy]
#print axioms kxMap_mul
end AtlasD6SourceCell