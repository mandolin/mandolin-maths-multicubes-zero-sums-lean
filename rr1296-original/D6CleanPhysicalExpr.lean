import D6CleanActualStartupSession
import D6Tag1FixedStartupFullReadback
namespace AtlasD6PhysicalExpr
open D6FormalActualPorts D6Tag1FixedDV GammaActualKxLane
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
inductive PE (I A:Type*) where
 | lit : PhysicalKx I A→PE I A
 | plus : PE I A→PE I A→PE I A
 | neg : PE I A→PE I A
 | times : PE I A→PE I A→PE I A
def add (d:I→A)(a b:PhysicalKx I A):PhysicalKx I A:=⟨fun j=>pAdd d (a.c j) (b.c j),pAdd d a.e b.e⟩
def neg (a:PhysicalKx I A):PhysicalKx I A:=⟨fun j=>pNeg (a.c j),pNeg a.e⟩
def replay (d:I→A)(u i q eu ei:Port I A):PE I A→PhysicalKx I A
 | .lit x=>x
 | .plus x y=>add d (replay d u i q eu ei x) (replay d u i q eu ei y)
 | .neg x=>neg (replay d u i q eu ei x)
 | .times x y=>kxMul d u i q eu ei (replay d u i q eu ei x) (replay d u i q eu ei y)
def readExpr (φ:A→+*K)(d:I→A):PE I A→Expr K
 | .lit x=>.lit (x.read φ d)
 | .plus x y=>.plus (readExpr φ d x) (readExpr φ d y)
 | .neg x=>.neg (readExpr φ d x)
 | .times x y=>.times (readExpr φ d x) (readExpr φ d y)
lemma read_add (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(x y:PhysicalKx I A):
 (add d x y).read φ d=GammaActualKxLane.plus (x.read φ d) (y.read φ d) := by
 simp only [add,PhysicalKx.read,GammaActualKxLane.plus,Function.comp_def,value_add φ d _ _ hd]
lemma read_neg (φ:A→+*K)(d:I→A)(x:PhysicalKx I A):
 (neg x).read φ d=GammaActualKxLane.neg (x.read φ d) := by
 simp only [neg,PhysicalKx.read,GammaActualKxLane.neg,Function.comp_def,D6FormalActualPorts.value_neg]
theorem read_replay (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:Port I A)(x:PE I A):
 (replay d u i q eu ei x).read φ d=(readExpr φ d x).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei) := by
 induction x with
 | lit a=>rfl
 | plus a b ha hb=>simp only [replay,readExpr,Expr.replay,read_add φ d hd,ha,hb]
 | neg a ha=>simp only [replay,readExpr,Expr.replay,read_neg,ha]
 | times a b ha hb=>simp only [replay,readExpr,Expr.replay,kxMul_read φ d hd,ha,hb]
#print axioms read_replay
end AtlasD6PhysicalExpr