import D6SourceGeneralNormLength
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualKxUnified
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
noncomputable def sourceEvalPoly (φ:A→+*K)(d:I→A)(f:Pair K→K)(a:List AT):K[X]:=
 pairEvalPoly f (a.map (SourceAtom.read φ d))
lemma sourceEvalPoly_mul (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(f:Pair K→K)
 (hz:f (scalarPair 0)=0)(hadd:∀x y,f (plus x y)=f x+f y)
 (hmul:∀x y,f (times (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) x y)=f x*f y)
 (a b:List AT):
 sourceEvalPoly φ d f (atomPolyMul d u i q eu ei a b)=sourceEvalPoly φ d f a*sourceEvalPoly φ d f b:=by
 unfold sourceEvalPoly
 rw [atomPolyMul_read φ d hd,pairEvalPoly_mul _ _ _ _ _ f hz hadd hmul]
theorem sourceHPow_eval (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(f:Pair K→K)
 (hz:f (scalarPair 0)=0)(hadd:∀x y,f (plus x y)=f x+f y)
 (hmul:∀x y,f (times (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) x y)=f x*f y)
 (a b:List AT)(n:Nat):
 sourceEvalPoly φ d f (sourceHPow d u i q eu ei a b n)=sourceEvalPoly φ d f a*(sourceEvalPoly φ d f b)^n:=by
 induction n with
 | zero=>simp [sourceHPow]
 | succ n ih=>
   change sourceEvalPoly φ d f (atomPolyMul d u i q eu ei (sourceHPow d u i q eu ei a b n) b)=_
   rw [sourceEvalPoly_mul φ d hd u i q eu ei f hz hadd hmul,ih,pow_succ,mul_assoc]
theorem sourceHFold_eval (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(f:Pair K→K)
 (hz:f (scalarPair 0)=0)(hadd:∀x y,f (plus x y)=f x+f y)
 (hmul:∀x y,f (times (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) x y)=f x*f y)
 (exp:Fin 9→Nat)(L:List (Fin 9))(a:List AT):
 sourceEvalPoly φ d f (L.foldl (fun h j=>sourceHPow d u i q eu ei h (sourceBlocks j) (exp j)) a)=
 sourceEvalPoly φ d f a*(L.map (fun j=>(sourceEvalPoly φ d f (sourceBlocks j))^(exp j))).prod:=by
 induction L generalizing a with
 | nil=>simp
 | cons j L ih=>
   simp only [List.foldl_cons,List.map_cons,List.prod_cons]
   rw [ih,sourceHPow_eval φ d hd u i q eu ei f hz hadd hmul,mul_assoc]
theorem sourceHGeneral_eval (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(f:Pair K→K)
 (hs:∀a,f (scalarPair a)=a)(hadd:∀x y,f (plus x y)=f x+f y)
 (hmul:∀x y,f (times (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) x y)=f x*f y)
 (exp:Fin 9→Nat):
 sourceEvalPoly φ d f (sourceHGeneral d u i q eu ei exp)=
 ((List.finRange 9).map (fun j=>(sourceEvalPoly φ d f (sourceBlocks j))^(exp j))).prod:=by
 unfold sourceHGeneral
 rw [sourceHFold_eval φ d hd u i q eu ei f (hs 0) hadd hmul]
 have h:sourceEvalPoly φ d f ([.kx (cubKx 1 0 0)]:List AT)=1:=by
   unfold sourceEvalPoly
   simp only [List.map_cons,List.map_nil,SourceAtom.read,cubKx_read,cubPair_scalar,Int.cast_one]
   unfold pairEvalPoly
   simp [D6LiteralTapes.polyOf,pairAt,hs,Fin.sum_univ_succ]
 rw [h,one_mul]
#print axioms sourceHGeneral_eval
end AtlasD6SourceCell
