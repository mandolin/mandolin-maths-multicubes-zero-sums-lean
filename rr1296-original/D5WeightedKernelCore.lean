import D5GenericFixedCore
namespace D5WeightedKernelCore
open D5GenericFixedCore
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
-- Precompute each weighted source numerator only once per row.
abbrev Weighted := Nat×Nat×Int
def literalWeighted (T:Table)(r:Nat):List Weighted :=
 (T.support r).map (fun p=>(p.1,p.2,T.f r p.1 p.2*(T.w p.1:Int)))
def checkWeighted (T:Table)(r:Nat)(W:List Weighted):Bool :=
 W==literalWeighted T r
def weightedTerm (T:Table)(c h:Nat)(p:Weighted):Int :=
 p.2.2*T.t p.1 c (other p.2.1 h)*fac p.2.1 (other p.2.1 h)
def fastKernel (T:Table)(c h:Nat)(W:List Weighted):Int :=
 W.foldl (fun a p=>a+weightedTerm T c h p) 0
def checkFastRow (T:Table)(W:List Weighted):Bool :=
 (List.range 24).all fun c=>(List.range 6).all fun h=>fastKernel T c h W==0
theorem fast_eq (T:Table)(r c h:Nat)(W:List Weighted)(E:checkWeighted T r W=true):
 fastKernel T c h W=kernelInt T r c h := by
 have H:W=literalWeighted T r:=by simpa only [checkWeighted,beq_iff_eq] using E
 rw [H]
 unfold fastKernel literalWeighted kernelInt
 rw [List.foldl_map]
 rfl
theorem row_from_fast (T:Table)(r:Nat)(W:List Weighted)
 (E:checkWeighted T r W=true)(F:checkFastRow T W=true):checkKernelRow T r=true := by
 apply List.all_eq_true.mpr
 intro c hc
 apply List.all_eq_true.mpr
 intro h hh
 have I:=(List.all_eq_true.mp F) c hc
 have J:=(List.all_eq_true.mp I) h hh
 rw [←fast_eq T r c h W E]
 exact J
#print axioms fast_eq
#print axioms row_from_fast
end D5WeightedKernelCore
