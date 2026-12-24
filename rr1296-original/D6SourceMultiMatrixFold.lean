import D6SourceWeightMap
import D6MultiWeightedAlpha
set_option linter.all false
namespace AtlasD6SourceExactAudit
open Matrix Polynomial AdjoinRoot D6FormalActualPorts GammaUpperProductionCore D6LiteralAdjMV AtlasD6MultiUpper AtlasD6WeightedUpper AtlasD6PhaseUpper AtlasD6PortMap
variable {I A B K:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][Field K][CharZero K]
local notation "PA" => Port I A
noncomputable def sourceMatrixFold {n:Nat}(d:I→A)(M:Matrix (Fin n) (Fin n) PA)(xs:List (Matrix (Fin n) (Fin n) PA)) :=
 xs.foldl (sourceMatMul d) M
theorem sourceMatrixFold_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(xs:List (Matrix (Fin n) (Fin n) PA)):
 (sourceMatrixFold d M xs).map (value φ d)=(M.map (value φ d))*(xs.map (fun N=>N.map (value φ d))).prod:=by
 unfold sourceMatrixFold
 induction xs generalizing M with
 | nil=>simp
 | cons N xs ih=>
   simp only [List.foldl_cons,List.map_cons,List.prod_cons,ih,sourceMatMul_read φ d hd,mul_assoc]
lemma sourceMatMulGeneral_map (f:A→+*B)(d:I→A){n:Nat}(M N:Matrix (Fin n) (Fin n) PA):
 (sourceMatMul d M N).map (portMap f)=sourceMatMul (f∘d) (M.map (portMap f)) (N.map (portMap f)):=by
 ext i j
 change (⟨f (∑k,flat d (M i k) (maxMat M)*flat d (N k j) (maxMat N)),fun l=>maxMat M l+maxMat N l⟩:Port I B)=⟨∑k,flat (f∘d) (portMap f (M i k)) (maxMat (M.map (portMap f)))*flat (f∘d) (portMap f (N k j)) (maxMat (N.map (portMap f))),fun l=>maxMat (M.map (portMap f)) l+maxMat (N.map (portMap f)) l⟩
 simp only [maxMat_map]
 congr 1
 simp only [map_sum,map_mul,flat_map]
theorem sourceMatrixFold_map (f:A→+*B)(d:I→A){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(xs:List (Matrix (Fin n) (Fin n) PA)):
 (sourceMatrixFold d M xs).map (portMap f)=sourceMatrixFold (f∘d) (M.map (portMap f)) (xs.map (fun N=>N.map (portMap f))):=by
 unfold sourceMatrixFold
 induction xs generalizing M with
 | nil=>rfl
 | cons N xs ih=>simp only [List.foldl_cons,List.map_cons,ih,sourceMatMulGeneral_map]
noncomputable def sourceMatrixOne {n:Nat}:Matrix (Fin n) (Fin n) PA:=fun i j=>if i=j then pConst 1 else pConst 0
theorem sourceMatrixOne_read (φ:A→+*K)(d:I→A){n:Nat}:
 (sourceMatrixOne (A:=A) (n:=n)).map (value φ d)=1:=by
 ext i j
 simp [sourceMatrixOne,Matrix.one_apply,value_const,apply_ite]
theorem sourceMatrixOne_map (f:A→+*B){n:Nat}:
 (sourceMatrixOne (I:=I) (A:=A) (n:=n)).map (portMap f)=sourceMatrixOne (I:=I) (A:=B):=by
 ext i j
 by_cases h:i=j <;> simp [sourceMatrixOne,h,const_map]
noncomputable def sourceOrderedProduct {n:Nat}(d:I→A)(xs:List (Matrix (Fin n) (Fin n) PA)):Matrix (Fin n) (Fin n) PA:=
 match xs with
 | []=>sourceMatrixOne
 | M::rest=>sourceMatrixFold d M rest
theorem sourceOrderedProduct_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0){n:Nat}(xs:List (Matrix (Fin n) (Fin n) PA)):
 (sourceOrderedProduct d xs).map (value φ d)=(xs.map (fun N=>N.map (value φ d))).prod:=by
 cases xs with
 | nil=>simpa only [sourceOrderedProduct,List.map_nil,List.prod_nil] using sourceMatrixOne_read φ d
 | cons M rest=>exact sourceMatrixFold_read φ d hd M rest
theorem sourceOrderedProduct_map (f:A→+*B)(d:I→A){n:Nat}(xs:List (Matrix (Fin n) (Fin n) PA)):
 (sourceOrderedProduct d xs).map (portMap f)=sourceOrderedProduct (f∘d) (xs.map (fun N=>N.map (portMap f))):=by
 cases xs with
 | nil=>simpa only [sourceOrderedProduct,List.map_nil] using sourceMatrixOne_map (I:=I) f
 | cons M rest=>exact sourceMatrixFold_map f d M rest
theorem sourceOrderedWeightedAlpha (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(f:K[X])(hf:f.Monic){m:Nat}(α:Fin m→AdjoinRoot f)
 (M:Fin m→Matrix (Fin f.natDegree) (Fin f.natDegree) PA)(wt:Fin m→Nat)
 (hm:∀i,(M i).map (value φ d)=alphaMatrix f hf (α i)):
 (sourceOrderedProduct d (repeatSlots M wt)).map (value φ d)=alphaMatrix f hf (∏i,α i^wt i):=by
 rw [sourceOrderedProduct_read φ d hd,←repeatSlots_prod α wt]
 have he:(alphaMatrix f hf) ((repeatSlots α wt).prod)=((repeatSlots α wt).map (alphaMatrix f hf)).prod:=by
   unfold alphaMatrix
   rw [map_list_prod]
 rw [he,repeatSlots_map,repeatSlots_map]
 congr 1
 congr 1
 funext j
 exact hm j
#print axioms sourceOrderedProduct_map
#print axioms sourceOrderedWeightedAlpha
end AtlasD6SourceExactAudit