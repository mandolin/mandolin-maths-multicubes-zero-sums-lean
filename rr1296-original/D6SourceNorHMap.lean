import D6SourcePolyMap
import D6SourceActualNorm
import D6SourceH
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap D6FormalActualPorts
variable {I A B:Type*}[Fintype I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
lemma atomPolyCb_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:List AT)(ha:AllGrounded S a):
 (atomPolyCb d u i q eu ei a).map (atomMap f)=
 atomPolyCb (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (a.map (atomMap f)):=by
 unfold atomPolyCb atomPolySq
 rw [atomPolyMul_map f S hS d u i q eu ei hu hi heu hei a _ ha (atomPolyMul_grounded S d u i q eu ei a a ha ha),
     atomPolyMul_map f S hS d u i q eu ei hu hi heu hei a a ha ha]
theorem atomNor_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a b c P:List AT)
 (ha:AllGrounded S a)(hb:AllGrounded S b)(hc:AllGrounded S c)(hP:AllGrounded S P):
 (atomNor d u i q eu ei a b c P).map (atomMap f)=
 atomNor (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (a.map (atomMap f)) (b.map (atomMap f)) (c.map (atomMap f)) (P.map (atomMap f)):=by
 let m:=atomPolyMul d u i q eu ei
 let cb:=atomPolyCb d u i q eu ei
 let sc:=atomPolyScale d u i q eu ei
 have mG (x y:List AT)(hx:AllGrounded S x)(hy:AllGrounded S y):AllGrounded S (m x y):=atomPolyMul_grounded S d u i q eu ei x y hx hy
 have cG (x:List AT)(hx:AllGrounded S x):AllGrounded S (cb x):=atomPolyCb_grounded S d u i q eu ei x hx
 have aG (x y:List AT)(hx:AllGrounded S x)(hy:AllGrounded S y):AllGrounded S (atomPolyAdd d x y):=atomPolyAdd_grounded S d x y hx hy
 unfold atomNor
 rw [atomPolySub_map,atomPolyAdd_map,atomPolyCb_map f S hS d u i q eu ei hu hi heu hei a ha]
 rw [atomPolyMul_map f S hS d u i q eu ei hu hi heu hei P _ hP (aG (cb b) (m P (cb c)) (cG b hb) (mG P (cb c) hP (cG c hc))),
   atomPolyAdd_map,atomPolyCb_map f S hS d u i q eu ei hu hi heu hei b hb,atomPolyMul_map f S hS d u i q eu ei hu hi heu hei P _ hP (cG c hc),atomPolyCb_map f S hS d u i q eu ei hu hi heu hei c hc]
 rw [atomPolyScale_map f S hS d u i q eu ei hu hi heu hei _ (.scalar 3)
    (mG P _ hP (mG (m a b) c (mG a b ha hb) hc)) (by change (3:A)∈S; norm_num)]
 rw [atomPolyMul_map f S hS d u i q eu ei hu hi heu hei P _ hP (mG (m a b) c (mG a b ha hb) hc),
   atomPolyMul_map f S hS d u i q eu ei hu hi heu hei _ c (mG a b ha hb) hc,
   atomPolyMul_map f S hS d u i q eu ei hu hi heu hei a b ha hb]
 simp [atomMap,map_ofNat]
lemma cubKx_grounded (S:Subring A)(a b c:Int):GroundedKx S (cubKx (I:=I) a b c):=fun j=>grounded_plain S _ (intCast_mem S _)
lemma cubKx_map (f:A→+*B)(a b c:Int):kxMap f (cubKx (I:=I) a b c)=cubKx a b c:=by
 simp [kxMap,cubKx,Function.comp_def,map_intCast]
lemma sourceH8_grounded (S:Subring A):AllGrounded S (sourceH8 (I:=I)):=by
 intro x hx
 simp only [sourceH8,List.mem_cons,List.not_mem_nil,or_false] at hx
 rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact cubKx_grounded S _ _ _
lemma sourceH9_grounded (S:Subring A):AllGrounded S (sourceH9 (I:=I)):=by
 intro x hx
 simp only [sourceH9,List.mem_cons,List.not_mem_nil,or_false] at hx
 rcases hx with rfl|rfl <;> exact cubKx_grounded S _ _ _
lemma sourceH8_map (f:A→+*B):(sourceH8 (I:=I)).map (atomMap f)=sourceH8:=by
 simp [sourceH8,atomMap,cubKx_map]
lemma sourceH9_map (f:A→+*B):(sourceH9 (I:=I)).map (atomMap f)=sourceH9:=by
 simp [sourceH9,atomMap,cubKx_map]
lemma sourceH0_grounded (S:Subring A)(d:I→A)(u i q eu ei:C0):AllGrounded S (sourceH0 d u i q eu ei):=by
 unfold sourceH0
 apply atomPolyMul_grounded
 · apply atomPolyMul_grounded
   · apply atomPolyMul_grounded
     · intro x hx
       simp at hx
       subst x
       exact cubKx_grounded S _ _ _
     · exact sourceH8_grounded S
   · exact sourceH9_grounded S
 · exact sourceH9_grounded S
theorem sourceH0_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:I→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei):
 (sourceH0 d u i q eu ei).map (atomMap f)=sourceH0 (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei):=by
 let m:=atomPolyMul d u i q eu ei
 let l:List AT:=[.kx (cubKx 1 0 0)]
 have hl:AllGrounded S l:=by intro x hx;simp [l] at hx;subst x;exact cubKx_grounded S _ _ _
 have h8:=sourceH8_grounded (I:=I) S
 have h9:=sourceH9_grounded (I:=I) S
 have mG (x y:List AT)(hx:AllGrounded S x)(hy:AllGrounded S y):AllGrounded S (m x y):=atomPolyMul_grounded S d u i q eu ei x y hx hy
 unfold sourceH0
 rw [atomPolyMul_map f S hS d u i q eu ei hu hi heu hei _ _ (mG (m l sourceH8) sourceH9 (mG l sourceH8 hl h8) h9) h9,
   atomPolyMul_map f S hS d u i q eu ei hu hi heu hei _ _ (mG l sourceH8 hl h8) h9,
   atomPolyMul_map f S hS d u i q eu ei hu hi heu hei _ _ hl h8,sourceH8_map,sourceH9_map]
 simp [l,atomMap,cubKx_map]
#print axioms atomNor_map
#print axioms sourceH0_map
end AtlasD6SourceCell