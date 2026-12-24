import D6SourceAtomTag
import D6SourceActualNorm
import D6SourceH
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def SourceAtom.asKx : AT→SourceKx I A
 | .scalar a=>sourceScalarKx a
 | .kx x=>x
lemma asKx_read (φ:A→+*K)(d:I→A)(x:AT):
 x.asKx.read φ d=x.read φ d:=by
 cases x<;>simp [SourceAtom.asKx,SourceAtom.read,scalarPair_read]
lemma polyMul_length (d:I→A)(u i q eu ei:C0)(a b:List AT):
 (atomPolyMul d u i q eu ei a b).length=a.length+b.length-1:=by simp [atomPolyMul]
lemma polyAdd_length (d:I→A)(a b:List AT):
 (atomPolyAdd d a b).length=max a.length b.length:=by simp [atomPolyAdd]
lemma polyNeg_length (a:List AT):(atomPolyNeg a).length=a.length:=by simp [atomPolyNeg]
lemma polyScale_length (d:I→A)(u i q eu ei:C0)(a:List AT)(b:AT):
 (atomPolyScale d u i q eu ei a b).length=a.length:=by simp [atomPolyScale]
lemma polyCb_length (d:I→A)(u i q eu ei:C0)(a:List AT):
 (atomPolyCb d u i q eu ei a).length=a.length+(a.length+a.length-1)-1:=by
 simp [atomPolyCb,atomPolySq,polyMul_length]
lemma polyMul_positive (d:I→A)(u i q eu ei:C0)(a b:List AT)(ha:0<a.length)(hb:0<b.length):
 0<(atomPolyMul d u i q eu ei a b).length:=by rw [polyMul_length];omega
lemma polyCb_positive (d:I→A)(u i q eu ei:C0)(a:List AT)(ha:0<a.length):
 0<(atomPolyCb d u i q eu ei a).length:=by rw [polyCb_length];omega
lemma polyCb_allKx (d:I→A)(u i q eu ei:C0)(a:List AT)(ha:0<a.length)(h:allKx a):
 allKx (atomPolyCb d u i q eu ei a):=by
 exact atomPolyMul_allKx d u i q eu ei a _ ha (polyMul_positive d u i q eu ei a a ha ha) (Or.inl h)
theorem atomNor_allKx (d:I→A)(u i q eu ei:C0)(a b c P:List AT)
 (ha:0<a.length)(hb:0<b.length)(hc:0<c.length)(hP:0<P.length)(hA:allKx a)(hB:allKx b)(hC:allKx c):
 allKx (atomNor d u i q eu ei a b c P):=by
 let ml:=atomPolyMul d u i q eu ei
 let cb:=atomPolyCb d u i q eu ei
 have hm (x y:List AT)(hx:0<x.length)(hy:0<y.length)(h:allKx x∨allKx y):allKx (ml x y):=atomPolyMul_allKx d u i q eu ei x y hx hy h
 have hp (x y:List AT)(hx:0<x.length)(hy:0<y.length):0<(ml x y).length:=polyMul_positive d u i q eu ei x y hx hy
 have hcb (x:List AT)(hx:0<x.length)(h:allKx x):allKx (cb x):=polyCb_allKx d u i q eu ei x hx h
 have hcp (x:List AT)(hx:0<x.length):0<(cb x).length:=polyCb_positive d u i q eu ei x hx
 let t:=ml P (cb c)
 have ht:=hm P (cb c) hP (hcp c hc) (Or.inr (hcb c hc hC))
 have htp:=hp P (cb c) hP (hcp c hc)
 let v:=atomPolyAdd d (cb b) t
 have hv:allKx v:=atomPolyAdd_allKx d _ _ (hcb b hb hB) ht
 have hvp:0<v.length:=by unfold v;rw [polyAdd_length];have hp:=hcp b hb;omega
 let s:=ml P v
 have hs:=hm P v hP hvp (Or.inr hv)
 let ab:=ml a b
 have hab:=hm a b ha hb (Or.inl hA)
 have habp:=hp a b ha hb
 let abc:=ml ab c
 have habc:=hm ab c habp hc (Or.inr hC)
 have habcp:=hp ab c habp hc
 have hPa:=hm P abc hP habcp (Or.inr habc)
 have hsc:=atomPolyScale_allKx d u i q eu ei (ml P abc) (.scalar 3) hPa
 exact atomPolyAdd_allKx d _ _ (atomPolyAdd_allKx d _ _ (hcb a ha hA) hs) (atomPolyNeg_allKx _ hsc)
theorem sourceNorm0_allKx (d:Fin 364→A)(u i q eu ei:Cell (Fin 364) A)(a:Fin 24→Port (Fin 364) A):
 allKx (sourceNorm0 d u i q eu ei a):=by
 unfold sourceNorm0
 apply atomNor_allKx
 · simp
 · simp
 · simp
 · simp
 · intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;rfl
 · intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;rfl
 · intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;rfl
theorem sourceNorm0_length (d:Fin 364→A)(u i q eu ei:Cell (Fin 364) A)(a:Fin 24→Port (Fin 364) A):
 (sourceNorm0 d u i q eu ei a).length=34:=by
 simp only [sourceNorm0,atomNor,atomPolySub,polyAdd_length,polyNeg_length,polyScale_length,polyMul_length,polyCb_length,List.length_ofFn,List.length_cons,List.length_nil]
 decide
#print axioms sourceNorm0_allKx
#print axioms sourceNorm0_length
end AtlasD6SourceCell