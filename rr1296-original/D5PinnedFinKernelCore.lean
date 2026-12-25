import D5PinnedSourceCloseCore
namespace D5PinnedFinKernelCore
open D5PinnedSourceCloseCore D5FixedCoreBridge
theorem finRange_map_val (n:Nat):(List.finRange n).map Fin.val=List.range n := by
 apply List.ext_getElem
 · simp
 · intro i h1 h2
   simp
theorem foldl_finRange_val {α:Type}(n:Nat)(f:α→Nat→α)(a:α):
 (List.finRange n).foldl (fun z j=>f z j.val) a=(List.range n).foldl f a := by
 rw [←finRange_map_val,List.foldl_map]
theorem step_congr {α β:Type}(xs:List α)(f g:β→α→β)(z:β)
   (h:∀x∈xs,∀a,f a x=g a x):xs.foldl f z=xs.foldl g z :=
 D5FullFixedLabel1.foldl_step_congr xs f g z h
theorem split_dense (N I:Nat)(f:Nat→Nat→Rat)(a:Rat):
 ((List.range N).flatMap (fun j=>(List.range I).map fun i=>(j,i))).foldl
  (fun z p=>z+f p.1 p.2) a =
 (List.range N).foldl (fun z j=>z+(List.range I).foldl (fun q i=>q+f j i) 0) a := by
 rw [List.foldl_flatMap]
 apply step_congr
 intro j hj z
 rw [List.foldl_map]
 rw [foldl_rat_sum,foldl_rat_sum,Rat.zero_add]
theorem triple_fin_dense (N I V:Nat)(f:Nat→Nat→Nat→Rat):
 (List.finRange N).foldl (fun a j=>a+(List.finRange I).foldl
    (fun b i=>b+(List.finRange V).foldl (fun c v=>c+f j.val i.val v.val) 0) 0) 0 =
 ((List.range N).flatMap (fun j=>(List.range I).map fun i=>(j,i))).foldl
    (fun a p=>a+(List.range V).foldl (fun c v=>c+f p.1 p.2 v) 0) 0 := by
 rw [split_dense N I (fun j i=>(List.range V).foldl (fun c v=>c+f j i v) 0) 0]
 rw [foldl_finRange_val N (fun a j=>a+(List.finRange I).foldl
    (fun b i=>b+(List.finRange V).foldl (fun c v=>c+f j i.val v.val) 0) 0) 0]
 apply step_congr
 intro j hj a
 congr 1
 rw [foldl_finRange_val I (fun b i=>b+(List.finRange V).foldl
   (fun c v=>c+f j i v.val) 0) 0]
 apply step_congr
 intro i hi b
 congr 1
 rw [foldl_finRange_val V (fun c v=>c+f j i v) 0]

def rawKernelFin1 (r:Fin 3)(c:Fin 24)(h:Fin 6):Rat :=
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
      z+pinnedTerm1 r.val c.val h.val j.val i.val v.val) 0) 0) 0
theorem actual_fin_kernel1 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 rawKernelFin1 r c h=0 := by
 unfold rawKernelFin1
 rw [triple_fin_dense]
 exact pinned_full_kernel1 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms actual_fin_kernel1

def rawKernelFin2 (r:Fin 3)(c:Fin 24)(h:Fin 6):Rat :=
 (List.finRange 27).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
      z+pinnedTerm2 r.val c.val h.val j.val i.val v.val) 0) 0) 0
theorem actual_fin_kernel2 (r:Fin 3)(c:Fin 24)(h:Fin 6):
 rawKernelFin2 r c h=0 := by
 unfold rawKernelFin2
 rw [triple_fin_dense]
 exact pinned_full_kernel2 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms actual_fin_kernel2
#print axioms finRange_map_val
#print axioms foldl_finRange_val
#print axioms step_congr
#print axioms split_dense
#print axioms triple_fin_dense
-- Literal arithmetic of actual GammaActualKxLane.rawIndex/rawFactor in its Rat instance.
def pinnedRawIndex (a b:Fin 6):Fin 6 :=
 ⟨(a.val%3+b.val%3)%3+3*((a.val/3+b.val/3)%2),by omega⟩
def pinnedRawFactor (a b:Fin 6):Rat :=
 (if a.val%3+b.val%3≥3 then 2 else 1)*(if a.val/3+b.val/3≥2 then -1 else 1)
theorem actual_index_eq1 (a b h:Fin 6) :
 pinnedRawIndex a b=h ↔ D5FullFixedLabel1.lane a.val b.val=h.val := by
 constructor
 · intro H; exact congrArg Fin.val H
 · intro H; exact Fin.ext H
theorem actual_index_eq2 (a b h:Fin 6) :
 pinnedRawIndex a b=h ↔ D5FullFixedLabel2.lane a.val b.val=h.val := by
 constructor
 · intro H; exact congrArg Fin.val H
 · intro H; exact Fin.ext H
theorem actual_factor_eq1 (a b:Fin 6):
 pinnedRawFactor a b=(D5FullFixedLabel1.fac a.val b.val:Rat) := by
 unfold pinnedRawFactor D5FullFixedLabel1.fac
 by_cases h:a.val%3+b.val%3≥3 <;> by_cases k:a.val/3+b.val/3≥2 <;> simp [h,k,Rat.mul_neg,Rat.mul_one]
theorem actual_factor_eq2 (a b:Fin 6):
 pinnedRawFactor a b=(D5FullFixedLabel2.fac a.val b.val:Rat) := by
 unfold pinnedRawFactor D5FullFixedLabel2.fac
 by_cases h:a.val%3+b.val%3≥3 <;> by_cases k:a.val/3+b.val/3≥2 <;> simp [h,k,Rat.mul_neg,Rat.mul_one]
#print axioms actual_index_eq1
#print axioms actual_index_eq2
#print axioms actual_factor_eq1
#print axioms actual_factor_eq2
end D5PinnedFinKernelCore
