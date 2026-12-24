import D6SourceKxMap
import D6SourceAtomTag
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap D6FormalActualPorts
variable {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
lemma grounded_sub (S:Subring A)(d:I→A)(x y:C0)(hx:Grounded S x)(hy:Grounded S y):Grounded S (sub d x y):=
 grounded_add S d x _ hx (grounded_neg S y hy)
lemma grounded_cub (S:Subring A)(d:I→A)(x y:Fin 3→C0)(hx:∀j,Grounded S (x j))(hy:∀j,Grounded S (y j))(j:Fin 3):
 Grounded S (sourceCub d x y j):=by
 fin_cases j
 · exact grounded_add S d _ _ (grounded_mul S _ _ (hx 0) (hy 0)) (grounded_mul S _ _ (grounded_plain S 2 (by norm_num)) (grounded_add S d _ _ (grounded_mul S _ _ (hx 1) (hy 2)) (grounded_mul S _ _ (hx 2) (hy 1))))
 · exact grounded_add S d _ _ (grounded_add S d _ _ (grounded_mul S _ _ (hx 0) (hy 1)) (grounded_mul S _ _ (hx 1) (hy 0))) (grounded_mul S _ _ (grounded_mul S _ _ (grounded_plain S 2 (by norm_num)) (hx 2)) (hy 2))
 · exact grounded_add S d _ _ (grounded_add S d _ _ (grounded_mul S _ _ (hx 0) (hy 2)) (grounded_mul S _ _ (hx 1) (hy 1))) (grounded_mul S _ _ (hx 2) (hy 0))
lemma grounded_lowMul (S:Subring A)(d:I→A)(x y:Fin 6→C0)(hx:∀j,Grounded S (x j))(hy:∀j,Grounded S (y j))(j:Fin 6):
 Grounded S (sourceKxLowMul d x y j):=by
 unfold sourceKxLowMul
 split_ifs
 · exact grounded_sub S d _ _ (grounded_cub S d _ _ (fun j=>hx _) (fun j=>hy _) _) (grounded_cub S d _ _ (fun j=>hx _) (fun j=>hy _) _)
 · exact grounded_add S d _ _ (grounded_cub S d _ _ (fun j=>hx _) (fun j=>hy _) _) (grounded_cub S d _ _ (fun j=>hx _) (fun j=>hy _) _)
def GroundedKx (S:Subring A)(x:SourceKx I A):Prop:=∀j,Grounded S (x.c j)
lemma groundedKx_mul (S:Subring A)(d:I→A)(u i q eu ei:C0)(x y:SourceKx I A)(hx:GroundedKx S x)(hy:GroundedKx S y):
 GroundedKx S (sourceKxMul d u i q eu ei x y):=fun j=>grounded_lowMul S d x.c y.c hx hy j
lemma groundedKx_sub (S:Subring A)(d:I→A)(x y:SourceKx I A)(hx:GroundedKx S x)(hy:GroundedKx S y):
 GroundedKx S (sourceKxSub d x y):=fun j=>grounded_sub S d _ _ (hx j) (hy j)
lemma groundedKx_add (S:Subring A)(d:I→A)(x y:SourceKx I A)(hx:GroundedKx S x)(hy:GroundedKx S y):
 GroundedKx S (sourceKxAdd d x y):=fun j=>grounded_add S d _ _ (hx j) (hy j)
lemma groundedKx_neg (S:Subring A)(x:SourceKx I A)(hx:GroundedKx S x):
 GroundedKx S (sourceKxNeg x):=fun j=>grounded_neg S _ (hx j)
lemma groundedKx_scalarMul (S:Subring A)(x:SourceKx I A)(a:A)(hx:GroundedKx S x)(ha:a∈S):
 GroundedKx S (sourceKxScalarMul (.plain a) x):=fun j=>grounded_mul S _ _ (hx j) (grounded_plain S a ha)
lemma groundedKx_scalarAdd (S:Subring A)(d:I→A)(x:SourceKx I A)(a:A)(hx:GroundedKx S x)(ha:a∈S):
 GroundedKx S (sourceKxScalarAdd d (.plain a) x):=by
 intro j
 apply grounded_add S d _ _ (hx j)
 by_cases h:j=0 <;> simp [h,Grounded,ha]
def GroundedAtom (S:Subring A):AT→Prop
 | .scalar a=>a∈S
 | .kx a=>GroundedKx S a
lemma groundedAtom_add (S:Subring A)(d:I→A)(x y:AT)(hx:GroundedAtom S x)(hy:GroundedAtom S y):
 GroundedAtom S (atomAdd d x y):=by
 cases x <;> cases y
 · exact S.add_mem hx hy
 · exact groundedKx_scalarAdd S d _ _ hy hx
 · exact groundedKx_scalarAdd S d _ _ hx hy
 · exact groundedKx_add S d _ _ hx hy
lemma groundedAtom_mul (S:Subring A)(d:I→A)(u i q eu ei:C0)(x y:AT)(hx:GroundedAtom S x)(hy:GroundedAtom S y):
 GroundedAtom S (atomMul d u i q eu ei x y):=by
 cases x <;> cases y
 · exact S.mul_mem hx hy
 · exact groundedKx_scalarMul S _ _ hy hx
 · exact groundedKx_scalarMul S _ _ hx hy
 · exact groundedKx_mul S d u i q eu ei _ _ hx hy
lemma groundedAtom_neg (S:Subring A)(x:AT)(hx:GroundedAtom S x):
 GroundedAtom S (atomNeg x):=by
 cases x
 · exact S.neg_mem hx
 · exact groundedKx_neg S _ hx
def atomMap (f:A→+*B):AT→SourceAtom I B
 | .scalar a=>.scalar (f a)
 | .kx x=>.kx (kxMap f x)
lemma kxMap_add (f:A→+*B)(d:I→A)(x y:SourceKx I A):kxMap f (sourceKxAdd d x y)=sourceKxAdd (f∘d) (kxMap f x) (kxMap f y):=by
 simp [kxMap,sourceKxAdd,cellMap_add,Function.comp_def]
lemma kxMap_neg (f:A→+*B)(x:SourceKx I A):kxMap f (sourceKxNeg x)=sourceKxNeg (kxMap f x):=by simp [kxMap,sourceKxNeg,cellMap_neg,Function.comp_def]
lemma kxMap_sub (f:A→+*B)(d:I→A)(x y:SourceKx I A):kxMap f (sourceKxSub d x y)=sourceKxSub (f∘d) (kxMap f x) (kxMap f y):=by simp [kxMap,sourceKxSub,cellMap_sub,Function.comp_def]
lemma kxMap_scalarMul (f:A→+*B)(a:A)(x:SourceKx I A):kxMap f (sourceKxScalarMul (.plain a) x)=sourceKxScalarMul (.plain (f a)) (kxMap f x):=by simp [kxMap,sourceKxScalarMul,cellMap_mul,Function.comp_def]
lemma kxMap_scalarAdd (f:A→+*B)(d:I→A)(a:A)(x:SourceKx I A):kxMap f (sourceKxScalarAdd d (.plain a) x)=sourceKxScalarAdd (f∘d) (.plain (f a)) (kxMap f x):=by
 simp only [kxMap,sourceKxScalarAdd,Function.comp_def,cellMap_add]
 congr 1
 funext j
 by_cases h:j=0 <;> simp [h]
theorem atomMap_add (f:A→+*B)(d:I→A)(x y:AT):atomMap f (atomAdd d x y)=atomAdd (f∘d) (atomMap f x) (atomMap f y):=by
 cases x<;>cases y<;>simp [atomMap,atomAdd,kxMap_add,kxMap_scalarAdd,map_add]
theorem atomMap_neg (f:A→+*B)(x:AT):atomMap f (atomNeg x)=atomNeg (atomMap f x):=by cases x<;>simp [atomMap,atomNeg,kxMap_neg,map_neg]
theorem atomMap_mul (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(x y:AT)(hx:GroundedAtom S x)(hy:GroundedAtom S y):
 atomMap f (atomMul d u i q eu ei x y)=atomMul (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (atomMap f x) (atomMap f y):=by
 cases x <;> cases y <;> simp [atomMap,atomMul,kxMap_scalarMul,map_mul]
 exact kxMap_mul f S hS d u i q eu ei hu hi heu hei _ _ hx hy
#print axioms atomMap_mul
#print axioms groundedAtom_mul
end AtlasD6SourceCell