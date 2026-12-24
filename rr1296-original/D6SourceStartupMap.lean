import D6SourceStartMap
import D6SourceStartup
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap D6FormalActualPorts D6Tag1FixedDV
variable {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell I A
local notation "KP" => SourceKx I A
lemma asKx_grounded (S:Subring A)(x:SourceAtom I A)(hx:GroundedAtom S x):GroundedKx S x.asKx:=by
 cases x with
 | kx x=>exact hx
 | scalar a=>
   change a∈S at hx
   intro j
   by_cases h:j=0
   · simpa [SourceAtom.asKx,sourceScalarKx,h,Grounded] using hx
   · simp [SourceAtom.asKx,sourceScalarKx,h,Grounded]
lemma asKx_map (f:A→+*B)(x:SourceAtom I A):kxMap f x.asKx=(atomMap f x).asKx:=by
 cases x with
 | kx x=>rfl
 | scalar a=>
   simp only [SourceAtom.asKx,atomMap,sourceScalarKx,kxMap,Function.comp_def,cellMap_plain,map_zero]
   congr 1
   funext j
   by_cases h:j=0 <;> simp [h]
attribute [local irreducible] sourceNorm0 sourceH0
lemma sourceHcoeff_grounded (S:Subring A)(d:Fin 364→A)(u i q eu ei:Cell (Fin 364) A)(k:Nat):
 GroundedKx S (sourceHcoeff d u i q eu ei k):=by
 unfold sourceHcoeff
 exact asKx_grounded S _ (atOrZero_grounded S _ (sourceH0_grounded S d u i q eu ei) k)
lemma sourceNcoeff_grounded (S:Subring A)(d:Fin 364→A)(u i q eu ei:Cell (Fin 364) A)(a:Fin 24→Port (Fin 364) A)(k:Nat):
 GroundedKx S (sourceNcoeff d u i q eu ei a k):=by
 unfold sourceNcoeff
 exact asKx_grounded S _ (atOrZero_grounded S _ (sourceNorm0_grounded S d u i q eu ei a) k)
lemma sourceHcoeff_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:Fin 364→A)(u i q eu ei:Cell (Fin 364) A)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(k:Nat):
 kxMap f (sourceHcoeff d u i q eu ei k)=sourceHcoeff (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) k:=by
 rw [sourceHcoeff,asKx_map,atomMap_atOrZero,sourceH0_map f S hS d u i q eu ei hu hi heu hei,sourceHcoeff]
lemma sourceNcoeff_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:Fin 364→A)(u i q eu ei:Cell (Fin 364) A)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:Fin 24→Port (Fin 364) A)(k:Nat):
 kxMap f (sourceNcoeff d u i q eu ei a k)=sourceNcoeff (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (portMap f∘a) k:=by
 rw [sourceNcoeff,asKx_map,atomMap_atOrZero,sourceNorm0_map f S hS d u i q eu ei hu hi heu hei,sourceNcoeff]
lemma sourceRow_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0)(D t:Nat→KP)(hD:∀k,GroundedKx S (D k))(ht:∀k,GroundedKx S (t k))(m j k:Nat):
 GroundedKx S (row (sourceKxSub d) (fun x y=>sourceKxMul d u i q eu ei y x) D m j t k):=by
 unfold row
 split
 · exact groundedKx_sub S d _ _ (ht k) (groundedKx_mul S d u i q eu ei _ _ (hD _) (ht _))
 · exact ht k
lemma sourceRow_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(D t:Nat→KP)(hD:∀k,GroundedKx S (D k))(ht:∀k,GroundedKx S (t k))(m j k:Nat):
 kxMap f (row (sourceKxSub d) (fun x y=>sourceKxMul d u i q eu ei y x) D m j t k)=
 row (sourceKxSub (f∘d)) (fun x y=>sourceKxMul (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) y x) (kxMap f∘D) m j (kxMap f∘t) k:=by
 unfold row
 split_ifs <;> simp only [Function.comp_apply,kxMap_sub,kxMap_mul f S hS d u i q eu ei hu hi heu hei _ _ (hD _) (ht _)]
theorem sourceDV_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(D t:Nat→KP)(hD:∀k,GroundedKx S (D k))(ht:∀k,GroundedKx S (t k))(m n k:Nat):
 kxMap f (sourceKxDV d u i q eu ei D t m n k)=
 sourceKxDV (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (kxMap f∘D) (kxMap f∘t) m n k:=by
 unfold sourceKxDV
 induction n generalizing t with
 | zero=>rfl
 | succ j ih=>
   rw [dv,dv,ih _ (fun l=>sourceRow_grounded S d u i q eu ei D t hD ht m j l)]
   congr 1
   funext l
   exact sourceRow_map f S hS d u i q eu ei hu hi heu hei D t hD ht m j l
theorem sourceStartupDV_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:Fin 364→A)(u i q eu ei:Cell (Fin 364) A)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:Fin 24→Port (Fin 364) A)(k:Nat):
 kxMap f (sourceStartupDV d u i q eu ei a k)=
 sourceStartupDV (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (portMap f∘a) k:=by
 unfold sourceStartupDV
 rw [sourceDV_map f S hS d u i q eu ei hu hi heu hei _ _ (sourceHcoeff_grounded S d u i q eu ei) (sourceNcoeff_grounded S d u i q eu ei a)]
 congr 1
 · exact funext (sourceHcoeff_map f S hS d u i q eu ei hu hi heu hei)
 · exact funext (sourceNcoeff_map f S hS d u i q eu ei hu hi heu hei a)
#print axioms sourceStartupDV_map
end AtlasD6SourceCell