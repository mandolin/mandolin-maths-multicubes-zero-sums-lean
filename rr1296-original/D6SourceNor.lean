import D6SourcePoly
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def pairPolyAdd (a b:List (Pair K)):List (Pair K):=
 (List.range (max a.length b.length)).map fun j=>plus (pairAt a j) (pairAt b j)
def pairPolyNeg (a:List (Pair K)):List (Pair K):=a.map GammaActualKxLane.neg
def pairPolySub (a b:List (Pair K)):List (Pair K):=pairPolyAdd a (pairPolyNeg b)
def pairPolyScale (u i q eu ei:K)(a:List (Pair K))(b:Pair K):List (Pair K):=a.map fun x=>times u i q eu ei x b
def pairPolySq (u i q eu ei:K)(a:List (Pair K)):List (Pair K):=pairPolyMul u i q eu ei a a
def pairPolyCb (u i q eu ei:K)(a:List (Pair K)):List (Pair K):=pairPolyMul u i q eu ei a (pairPolySq u i q eu ei a)
def pairNor (u i q eu ei:K)(a b c P:List (Pair K)):List (Pair K):=
 let ml:=pairPolyMul u i q eu ei
 let cb:=pairPolyCb u i q eu ei
 let sc:=pairPolyScale u i q eu ei
 pairPolySub (pairPolyAdd (cb a) (ml P (pairPolyAdd (cb b) (ml P (cb c))))) (sc (ml P (ml (ml a b) c)) (scalarPair 3))
lemma atomPolyAdd_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(a b:List AT):
 (atomPolyAdd d a b).map (SourceAtom.read φ d)=pairPolyAdd (a.map (SourceAtom.read φ d)) (b.map (SourceAtom.read φ d)):=by
 simp [atomPolyAdd,pairPolyAdd,List.map_map,Function.comp_def,atomAdd_read φ d hd,atOrZero_read]
lemma atomPolyNeg_read (φ:A→+*K)(d:I→A)(a:List AT):
 (atomPolyNeg a).map (SourceAtom.read φ d)=pairPolyNeg (a.map (SourceAtom.read φ d)):=by
 simp [atomPolyNeg,pairPolyNeg,List.map_map,Function.comp_def,atomNeg_read]
lemma atomPolySub_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(a b:List AT):
 (atomPolySub d a b).map (SourceAtom.read φ d)=pairPolySub (a.map (SourceAtom.read φ d)) (b.map (SourceAtom.read φ d)):=by
 rw [atomPolySub,atomPolyAdd_read φ d hd,atomPolyNeg_read,pairPolySub]
lemma atomPolyScale_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:C0)(a:List AT)(b:AT):
 let V:=D6FormalActualPorts.value φ d
 (atomPolyScale d u i q eu ei a b).map (SourceAtom.read φ d)=pairPolyScale (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)) (a.map (SourceAtom.read φ d)) (b.read φ d):=by
 simp [atomPolyScale,pairPolyScale,List.map_map,Function.comp_def,atomMul_read φ d hd]
theorem atomNor_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:C0)(a b c P:List AT):
 let f:=SourceAtom.read φ d
 let V:=D6FormalActualPorts.value φ d
 (atomNor d u i q eu ei a b c P).map f=pairNor (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)) (a.map f) (b.map f) (c.map f) (P.map f):=by
 simp only [atomNor,pairNor,atomPolyCb,atomPolySq,pairPolyCb,pairPolySq,atomPolySub_read φ d hd,atomPolyAdd_read φ d hd,atomPolyMul_read φ d hd,atomPolyScale_read φ d hd,SourceAtom.read,map_ofNat]
#print axioms atomNor_read
end AtlasD6SourceCell