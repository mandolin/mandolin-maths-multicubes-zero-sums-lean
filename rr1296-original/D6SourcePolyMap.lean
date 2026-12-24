import D6SourceAtomMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap D6FormalActualPorts
variable {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def AllGrounded (S:Subring A)(L:List AT):Prop:=∀x∈L,GroundedAtom S x
lemma atOrZero_grounded (S:Subring A)(a:List AT)(ha:AllGrounded S a)(j:Nat):
 GroundedAtom S (atOrZero a j):=by
 unfold atOrZero
 by_cases h:j<a.length
 · rw [List.getElem?_eq_getElem h,Option.getD_some]
   exact ha _ (List.getElem_mem h)
 · rw [List.getElem?_eq_none (Nat.le_of_not_lt h),Option.getD_none]
   exact S.zero_mem
lemma atomMap_atOrZero (f:A→+*B)(a:List AT)(j:Nat):
 atomMap f (atOrZero a j)=atOrZero (a.map (atomMap f)) j:=by
 unfold atOrZero
 cases h:a[j]? <;> simp [List.getElem?_map,h,atomMap,map_zero]
lemma polyFold_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0)(a b:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b)(ps:List (Nat×Nat))(h:AT)(hh:GroundedAtom S h):
 GroundedAtom S (ps.foldl (fun h p=>atomAdd d h (atomMul d u i q eu ei (atOrZero a p.1) (atOrZero b p.2))) h):=by
 induction ps generalizing h with
 | nil=>exact hh
 | cons p ps ih=>exact ih _ (groundedAtom_add S d _ _ hh (groundedAtom_mul S d u i q eu ei _ _ (atOrZero_grounded S a ha _) (atOrZero_grounded S b hb _)))
lemma atomPolyMul_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0)(a b:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b):
 AllGrounded S (atomPolyMul d u i q eu ei a b):=by
 intro x hx
 unfold atomPolyMul at hx
 obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hx
 exact polyFold_grounded S d u i q eu ei a b ha hb _ _ S.zero_mem
lemma atomPolyAdd_grounded (S:Subring A)(d:I→A)(a b:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b):
 AllGrounded S (atomPolyAdd d a b):=by
 intro x hx
 unfold atomPolyAdd at hx
 obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hx
 exact groundedAtom_add S d _ _ (atOrZero_grounded S a ha _) (atOrZero_grounded S b hb _)
lemma atomPolyNeg_grounded (S:Subring A)(a:List AT)(ha:AllGrounded S a):AllGrounded S (atomPolyNeg a):=by
 intro x hx
 obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
 exact groundedAtom_neg S y (ha y hy)
lemma atomPolyScale_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0)(a:List AT)(b:AT)(ha:AllGrounded S a)(hb:GroundedAtom S b):
 AllGrounded S (atomPolyScale d u i q eu ei a b):=by
 intro x hx
 obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
 exact groundedAtom_mul S d u i q eu ei y b (ha y hy) hb
lemma atomPolySub_grounded (S:Subring A)(d:I→A)(a b:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b):AllGrounded S (atomPolySub d a b):=
 atomPolyAdd_grounded S d a _ ha (atomPolyNeg_grounded S b hb)
lemma atomPolyCb_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0)(a:List AT)(ha:AllGrounded S a):AllGrounded S (atomPolyCb d u i q eu ei a):=
 atomPolyMul_grounded S d u i q eu ei a _ ha (atomPolyMul_grounded S d u i q eu ei a a ha ha)
lemma atomNor_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0)(a b c P:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b)(hc:AllGrounded S c)(hP:AllGrounded S P):AllGrounded S (atomNor d u i q eu ei a b c P):=by
 unfold atomNor
 apply atomPolySub_grounded
 · apply atomPolyAdd_grounded
   · exact atomPolyCb_grounded S d u i q eu ei a ha
   · apply atomPolyMul_grounded
     · exact hP
     · apply atomPolyAdd_grounded
       · exact atomPolyCb_grounded S d u i q eu ei b hb
       · exact atomPolyMul_grounded S d u i q eu ei P _ hP (atomPolyCb_grounded S d u i q eu ei c hc)
 · apply atomPolyScale_grounded
   · apply atomPolyMul_grounded
     · exact hP
     · exact atomPolyMul_grounded S d u i q eu ei _ c (atomPolyMul_grounded S d u i q eu ei a b ha hb) hc
   · change (3:A)∈S
     norm_num
lemma polyFold_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)
 (a b:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b)(ps:List (Nat×Nat))(h:AT):
 atomMap f (ps.foldl (fun h p=>atomAdd d h (atomMul d u i q eu ei (atOrZero a p.1) (atOrZero b p.2))) h)=
 ps.foldl (fun h p=>atomAdd (f∘d) h (atomMul (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (atOrZero (a.map (atomMap f)) p.1) (atOrZero (b.map (atomMap f)) p.2))) (atomMap f h):=by
 induction ps generalizing h with
 | nil=>rfl
 | cons p ps ih=>
   rw [List.foldl_cons,List.foldl_cons,ih,atomMap_add,atomMap_mul f S hS d u i q eu ei hu hi heu hei _ _ (atOrZero_grounded S a ha _) (atOrZero_grounded S b hb _),atomMap_atOrZero,atomMap_atOrZero]
theorem atomPolyMul_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a b:List AT)(ha:AllGrounded S a)(hb:AllGrounded S b):
 (atomPolyMul d u i q eu ei a b).map (atomMap f)=
 atomPolyMul (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (a.map (atomMap f)) (b.map (atomMap f)):=by
 unfold atomPolyMul
 simp only [List.length_map,List.map_map,Function.comp_def]
 apply List.map_congr_left
 intro k hk
 exact (polyFold_map f S hS d u i q eu ei hu hi heu hei a b ha hb _ (.scalar 0)).trans (by simp [atomMap,Function.comp_def])
theorem atomPolyAdd_map (f:A→+*B)(d:I→A)(a b:List AT):
 (atomPolyAdd d a b).map (atomMap f)=atomPolyAdd (f∘d) (a.map (atomMap f)) (b.map (atomMap f)):=by
 simp [atomPolyAdd,List.map_map,Function.comp_def,atomMap_add,atomMap_atOrZero]
theorem atomPolyNeg_map (f:A→+*B)(a:List AT):(atomPolyNeg a).map (atomMap f)=atomPolyNeg (a.map (atomMap f)):=by simp [atomPolyNeg,List.map_map,Function.comp_def,atomMap_neg]
theorem atomPolySub_map (f:A→+*B)(d:I→A)(a b:List AT):
 (atomPolySub d a b).map (atomMap f)=atomPolySub (f∘d) (a.map (atomMap f)) (b.map (atomMap f)):=by rw [atomPolySub,atomPolyAdd_map,atomPolyNeg_map,atomPolySub]
theorem atomPolyScale_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:List AT)(b:AT)(ha:AllGrounded S a)(hb:GroundedAtom S b):
 (atomPolyScale d u i q eu ei a b).map (atomMap f)=atomPolyScale (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (a.map (atomMap f)) (atomMap f b):=by
 simp only [atomPolyScale,List.map_map,Function.comp_def]
 apply List.map_congr_left
 intro x hx
 exact atomMap_mul f S hS d u i q eu ei hu hi heu hei x b (ha x hx) hb
#print axioms atomPolyMul_map
#print axioms atomNor_grounded
end AtlasD6SourceCell