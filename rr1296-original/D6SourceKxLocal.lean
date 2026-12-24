import D6SourceCellLocal
import D6SourceKxWhole
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
lemma localCell_sub {S:I→Prop}{f g:(I→A)→C0}(hf:CellLocal S f)(hg:CellLocal S g):
 CellLocal S (fun d=>sub d (f d) (g d)):=localCell_add hf (localCell_neg hg)
lemma localCell_cub {S:I→Prop}(x y:Fin 3→(I→A)→C0)(hx:∀j,CellLocal S (x j))(hy:∀j,CellLocal S (y j))(j:Fin 3):
 CellLocal S (fun d=>sourceCub d (fun j=>x j d) (fun j=>y j d) j):=by
 fin_cases j
 · exact localCell_add (localCell_mul (hx 0) (hy 0)) (localCell_mul (localCell_plain S 2) (localCell_add (localCell_mul (hx 1) (hy 2)) (localCell_mul (hx 2) (hy 1))))
 · exact localCell_add (localCell_add (localCell_mul (hx 0) (hy 1)) (localCell_mul (hx 1) (hy 0))) (localCell_mul (localCell_mul (localCell_plain S 2) (hx 2)) (hy 2))
 · exact localCell_add (localCell_add (localCell_mul (hx 0) (hy 2)) (localCell_mul (hx 1) (hy 1))) (localCell_mul (hx 2) (hy 0))
lemma localCell_lowMul {S:I→Prop}(x y:Fin 6→(I→A)→C0)(hx:∀j,CellLocal S (x j))(hy:∀j,CellLocal S (y j))(j:Fin 6):
 CellLocal S (fun d=>sourceKxLowMul d (fun j=>x j d) (fun j=>y j d) j):=by
 by_cases h:j.val<3
 · simpa only [sourceKxLowMul,h,dif_pos] using localCell_sub (localCell_cub (fun i:Fin 3=>x ⟨i.val,by omega⟩) (fun i:Fin 3=>y ⟨i.val,by omega⟩) (fun i=>hx _) (fun i=>hy _) ⟨j.val,h⟩) (localCell_cub (fun i:Fin 3=>x ⟨i.val+3,by omega⟩) (fun i:Fin 3=>y ⟨i.val+3,by omega⟩) (fun i=>hx _) (fun i=>hy _) ⟨j.val,h⟩)
 · simpa only [sourceKxLowMul,h,dif_neg,dite_false] using localCell_add (localCell_cub (fun i:Fin 3=>x ⟨i.val,by omega⟩) (fun i:Fin 3=>y ⟨i.val+3,by omega⟩) (fun i=>hx _) (fun i=>hy _) ⟨j.val-3,by omega⟩) (localCell_cub (fun i:Fin 3=>x ⟨i.val+3,by omega⟩) (fun i:Fin 3=>y ⟨i.val,by omega⟩) (fun i=>hx _) (fun i=>hy _) ⟨j.val-3,by omega⟩)
lemma localCell_pow {S:I→Prop}{x:(I→A)→C0}(hx:CellLocal S x)(n:Nat):CellLocal S (fun d=>cellPow (x d) n):=by
 induction n with
 | zero=>exact localCell_plain S 1
 | succ n ih=>exact localCell_mul ih hx
lemma localCell_errorCell {S:I→Prop}{u i eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(heu:CellLocal S eu)(hei:CellLocal S ei)(U J:Nat):
 CellLocal S (fun d=>sourceErrorCell d (u d) (i d) (eu d) (ei d) U J):=by
 by_cases hU:U≥3 <;> by_cases hJ:J≥2
 · simpa only [sourceErrorCell,if_pos hU,if_pos hJ,if_pos (Or.inl hU:U≥3∨J≥2)] using localCell_mul (localCell_add (localCell_mul heu (localCell_pow hi J)) (localCell_mul hei (localCell_plain S 2))) (localCell_pow hu (U%3))
 · simpa only [sourceErrorCell,if_pos hU,if_neg hJ,if_pos (Or.inl hU:U≥3∨J≥2)] using localCell_mul (localCell_mul heu (localCell_pow hi J)) (localCell_pow hu (U%3))
 · simpa only [sourceErrorCell,if_neg hU,if_pos hJ,if_pos (Or.inr hJ:U≥3∨J≥2)] using localCell_mul (localCell_add (localCell_plain S 0) (localCell_mul hei (localCell_plain S 1))) (localCell_pow hu (U%3))
 · simpa only [sourceErrorCell,if_neg hU,if_neg hJ,if_neg (show ¬(U≥3∨J≥2) from fun h=>h.elim hU hJ)] using (localCell_plain S (0:A))
lemma localCell_errorTerm {S:I→Prop}{x y z:(I→A)→C0}(hx:CellLocal S x)(hy:CellLocal S y)(hz:CellLocal S z):
 CellLocal S (fun d=>sourceErrorTerm (x d) (y d) (z d)):=by
 refine ⟨?_,?_⟩
 · intro d
   unfold sourceErrorTerm
   dsimp only
   split
   · rw [mul_port,mul_port];exact mul_support (mul_support (hx.1 d) (hy.1 d)) (hz.1 d)
   · exact den_const S 0
 · intro d e h
   dsimp only
   rw [hx.2 d e h,hy.2 d e h,hz.2 d e h]
lemma localCell_errorProduct {S:I→Prop}{u i q eu ei xe ye:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)(hxe:CellLocal S xe)(hye:CellLocal S ye)
 (x y:Fin 6→(I→A)→C0)(hx:∀j,CellLocal S (x j))(hy:∀j,CellLocal S (y j)):
 CellLocal S (fun d=>sourceKxErrorProduct d (u d) (i d) (q d) (eu d) (ei d) (fun j=>x j d) (fun j=>y j d) (xe d) (ye d)):=by
 have hh := localCell_add (localCell_mul hxe (localCell_val hu hi hq hye y hy)) (localCell_mul (localCell_low hu hi x hx) hye)
 have hl:∀ t∈errListFamily id u i eu ei x y,CellLocal S t:=by
   intro t ht
   obtain ⟨l,hl,ht⟩:=List.mem_flatten.mp ht
   obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hl
   obtain ⟨b,rfl⟩:=List.mem_ofFn.mp ht
   exact localCell_errorTerm (hx a) (hy b) (localCell_errorCell hu hi heu hei _ _)
 have H:=localCell_fold (errListFamily id u i eu ei x y) _ hh hl
 simpa only [errListFamily_map,sourceKxErrorProduct,id_eq] using H
def KxLocal (S:I→Prop)(x:(I→A)→SourceKx I A):Prop:=(∀j,CellLocal S (fun d=>(x d).c j))∧CellLocal S (fun d=>(x d).e)
theorem localKx_mul {S:I→Prop}{u i q eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {x y:(I→A)→SourceKx I A}(hx:KxLocal S x)(hy:KxLocal S y):
 KxLocal S (fun d=>sourceKxMul d (u d) (i d) (q d) (eu d) (ei d) (x d) (y d)):=
 ⟨fun j=>localCell_lowMul _ _ hx.1 hy.1 j,localCell_errorProduct hu hi hq heu hei hx.2 hy.2 _ _ hx.1 hy.1⟩
theorem localKx_sub {S:I→Prop}{x y:(I→A)→SourceKx I A}(hx:KxLocal S x)(hy:KxLocal S y):
 KxLocal S (fun d=>sourceKxSub d (x d) (y d)):=
 ⟨fun j=>localCell_sub (hx.1 j) (hy.1 j),localCell_sub hx.2 hy.2⟩
#print axioms localKx_mul
end AtlasD6SourceCell