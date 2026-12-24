import D6SourceNorHMap
import D6SourceStartupRead
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap D6FormalActualPorts D6Tag1ActualBasis
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "PA" => Port (Fin 364) A
local notation "CA" => Cell (Fin 364) A
local notation "TA" => SourceAtom (Fin 364) A
lemma grounded_fold (S:Subring A)(d:Fin 364→A)(L:List CA)(x:CA)(hx:Grounded S x)(hL:∀t∈L,Grounded S t):
 Grounded S (L.foldl (add d) x):=by
 induction L generalizing x with
 | nil=>exact hx
 | cons t L ih=>exact ih _ (grounded_add S d _ _ hx (hL t (by simp))) (fun y hy=>hL y (by simp [hy]))
lemma startCellTerm_grounded (S:Subring A)(t:Int)(x:PA):Grounded S (startCellTerm t x):=by
 by_cases h:t=0 <;> simp [startCellTerm,h,Grounded]
lemma startCellTerm_map (f:A→+*B)(t:Int)(x:PA):
 cellMap f (startCellTerm t x)=startCellTerm t (portMap f x):=by
 by_cases h:t=0 <;> simp [startCellTerm,h,cellMap,mul_map,const_map,map_intCast]
lemma sourceStartCoeff_grounded (S:Subring A)(d:Fin 364→A)(a:Fin 24→PA)(r:Fin 30)(k:Fin 6):
 Grounded S (sourceStartCoeff d a r k):=by
 unfold sourceStartCoeff cellSum
 apply grounded_fold S d _ _ (grounded_plain S 0 S.zero_mem)
 intro x hx
 obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hx
 exact startCellTerm_grounded S _ _
lemma sourceStartCoeff_map (f:A→+*B)(d:Fin 364→A)(a:Fin 24→PA)(r:Fin 30)(k:Fin 6):
 cellMap f (sourceStartCoeff d a r k)=sourceStartCoeff (f∘d) (portMap f∘a) r k:=by
 unfold sourceStartCoeff cellSum
 rw [cellMap_fold,List.map_ofFn]
 simp only [Function.comp_def,startCellTerm_map,cellMap_plain,map_zero]
lemma typedStart_grounded (S:Subring A)(d:Fin 364→A)(a:Fin 24→PA)(r:Fin 30):GroundedKx S (typedStart d a r):=
 fun j=>sourceStartCoeff_grounded S d a r j
lemma typedStart_map (f:A→+*B)(d:Fin 364→A)(a:Fin 24→PA)(r:Fin 30):
 kxMap f (typedStart d a r)=typedStart (f∘d) (portMap f∘a) r:=by
 simp [typedStart,kxMap,Function.comp_def,sourceStartCoeff_map]
theorem sourceNorm0_grounded (S:Subring A)(d:Fin 364→A)(u i q eu ei:CA)(a:Fin 24→PA):
 AllGrounded S (sourceNorm0 d u i q eu ei a):=by
 unfold sourceNorm0
 apply atomNor_grounded
 · intro x hx; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact typedStart_grounded S d a _
 · intro x hx; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact typedStart_grounded S d a _
 · intro x hx; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact typedStart_grounded S d a _
 · intro x hx
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> change (_:A)∈S <;> norm_num
theorem sourceNorm0_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:Fin 364→A)(u i q eu ei:CA)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:Fin 24→PA):
 (sourceNorm0 d u i q eu ei a).map (atomMap f)=
 sourceNorm0 (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (portMap f∘a):=by
 have h (n:Nat)(r:Fin n→Fin 30):AllGrounded S (List.ofFn fun j=>SourceAtom.kx (typedStart d a (r j))):=by
   intro x hx; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact typedStart_grounded S d a _
 have hP:AllGrounded S ([.scalar (-8192),.scalar 0,.scalar 0,.scalar 0,.scalar 0,.scalar 0,.scalar 128]:List TA):=by
   intro x hx
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> change (_:A)∈S <;> norm_num
 unfold sourceNorm0
 rw [atomNor_map f S hS d u i q eu ei hu hi heu hei _ _ _ _ (h 12 _) (h 10 _) (h 8 _) hP]
 simp only [List.map_ofFn,Function.comp_def,atomMap,typedStart_map,List.map_cons,List.map_nil,map_zero,map_neg,map_ofNat]
#print axioms sourceNorm0_map
end AtlasD6SourceCell