import D6SourceAtomRead
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def atOrZero (a:List AT)(j:Nat):AT:=a[j]?.getD (.scalar 0)
def atomPolyAdd (d:I→A)(a b:List AT):List AT:=
 (List.range (max a.length b.length)).map (fun j=>atomAdd d (atOrZero a j) (atOrZero b j))
def atomPolyNeg (a:List AT):List AT:=a.map atomNeg
def atomPolySub (d:I→A)(a b:List AT):List AT:=atomPolyAdd d a (atomPolyNeg b)
def atomPolyScale (d:I→A)(u i q eu ei:C0)(a:List AT)(b:AT):List AT:=a.map (fun x=>atomMul d u i q eu ei x b)
def polyIndexPairs (m n k:Nat):List (Nat×Nat):=
 ((List.range m).flatMap fun j=>(List.range n).map fun l=>(j,l)).filter (fun p=>p.1+p.2==k)
def atomPolyMul (d:I→A)(u i q eu ei:C0)(a b:List AT):List AT:=
 (List.range (a.length+b.length-1)).map fun k=>
  (polyIndexPairs a.length b.length k).foldl (fun h p=>atomAdd d h (atomMul d u i q eu ei (atOrZero a p.1) (atOrZero b p.2))) (.scalar 0)
def atomPolySq (d:I→A)(u i q eu ei:C0)(a:List AT):List AT:=atomPolyMul d u i q eu ei a a
def atomPolyCb (d:I→A)(u i q eu ei:C0)(a:List AT):List AT:=atomPolyMul d u i q eu ei a (atomPolySq d u i q eu ei a)
def atomNor (d:I→A)(u i q eu ei:C0)(a b c P:List AT):List AT:=
 let ad:=atomPolyAdd d
 let ml:=atomPolyMul d u i q eu ei
 let cb:=atomPolyCb d u i q eu ei
 let sc:=atomPolyScale d u i q eu ei
 atomPolySub d (ad (cb a) (ml P (ad (cb b) (ml P (cb c))))) (sc (ml P (ml (ml a b) c)) (.scalar 3))
def pairAt (a:List (Pair K))(j:Nat):Pair K:=a[j]?.getD (scalarPair 0)
def pairPolyMul (u i q eu ei:K)(a b:List (Pair K)):List (Pair K):=
 (List.range (a.length+b.length-1)).map fun k=>
  (polyIndexPairs a.length b.length k).foldl (fun h p=>plus h (times u i q eu ei (pairAt a p.1) (pairAt b p.2))) (scalarPair 0)
lemma atOrZero_read (φ:A→+*K)(d:I→A)(a:List AT)(j:Nat):
 (atOrZero a j).read φ d=pairAt (a.map (SourceAtom.read φ d)) j:=by
 cases h:a[j]? <;> simp [atOrZero,pairAt,List.getElem?_map,h,SourceAtom.read]
lemma polyFold_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:C0)(a b:List AT)(ps:List (Nat×Nat))(h:AT):
 let f:=SourceAtom.read φ d
 let V:=D6FormalActualPorts.value φ d
 f (ps.foldl (fun h p=>atomAdd d h (atomMul d u i q eu ei (atOrZero a p.1) (atOrZero b p.2))) h)=
 ps.foldl (fun h p=>plus h (times (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)) (pairAt (a.map f) p.1) (pairAt (b.map f) p.2))) (f h):=by
 dsimp only
 induction ps generalizing h with
 | nil=>rfl
 | cons p ps ih=>
   rw [List.foldl_cons,List.foldl_cons,ih,atomAdd_read φ d hd,atomMul_read φ d hd,atOrZero_read,atOrZero_read]
theorem atomPolyMul_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:C0)(a b:List AT):
 let f:=SourceAtom.read φ d
 let V:=D6FormalActualPorts.value φ d
 (atomPolyMul d u i q eu ei a b).map f=
 pairPolyMul (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)) (a.map f) (b.map f):=by
 dsimp only
 unfold atomPolyMul pairPolyMul
 simp only [List.length_map,List.map_map,Function.comp_def]
 apply List.map_congr_left
 intro k hk
 exact (polyFold_read φ d hd u i q eu ei a b _ (.scalar 0)).trans (by simp [SourceAtom.read])
#print axioms atomPolyMul_read
end AtlasD6SourceCell