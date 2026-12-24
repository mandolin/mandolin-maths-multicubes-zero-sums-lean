import D6SourceAtom
import D6SourceKxOrder
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
lemma scalarPair_add (a b:K):scalarPair (a+b)=plus (scalarPair a) (scalarPair b):=by
 unfold scalarPair plus
 congr 1
 · funext j
   by_cases h:j=0 <;> simp [h]
 · simp
lemma scalarPair_neg (a:K):scalarPair (-a)=GammaActualKxLane.neg (scalarPair a):=by
 unfold scalarPair GammaActualKxLane.neg
 congr 1
 · funext j
   by_cases h:j=0 <;> simp [h]
 · simp
lemma pairPlus_swap (x y:Pair K):plus x y=plus y x:=by
 simp [plus,add_comm]
lemma scalarPair_mul (u i q eu ei a b:K):scalarPair (a*b)=times u i q eu ei (scalarPair a) (scalarPair b):=by
 rw [scalarPair_times]
 unfold scalarPair
 congr 1 <;> simp
theorem atomAdd_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(x y:AT):
 (atomAdd d x y).read φ d=plus (x.read φ d) (y.read φ d):=by
 cases x <;> cases y
 · simp [atomAdd,SourceAtom.read,map_add,scalarPair_add]
 · simp [atomAdd,SourceAtom.read,scalarAdd_read φ d hd,pairPlus_swap]
 · simp [atomAdd,SourceAtom.read,scalarAdd_read φ d hd]
 · simp [atomAdd,SourceAtom.read,sourceKxAdd_read φ d hd]
theorem atomNeg_read (φ:A→+*K)(d:I→A)(x:AT):
 (atomNeg x).read φ d=GammaActualKxLane.neg (x.read φ d):=by
 cases x <;> simp [atomNeg,SourceAtom.read,scalarPair_neg,sourceKxNeg_read]
theorem atomMul_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:C0)(x y:AT):
 (atomMul d u i q eu ei x y).read φ d=
 times (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) (x.read φ d) (y.read φ d):=by
 cases x <;> cases y
 · simp only [atomMul,SourceAtom.read,map_mul]
   exact scalarPair_mul _ _ _ _ _ _ _
 · simp only [atomMul,SourceAtom.read]
   rw [pairTimes_swap]
   exact scalarMul_read φ d (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) _ _
 · simp only [atomMul,SourceAtom.read]
   exact scalarMul_read φ d (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) _ _
 · simp [atomMul,SourceAtom.read,sourceKxMul_read φ d hd]
#print axioms atomAdd_read
#print axioms atomMul_read
end AtlasD6SourceCell