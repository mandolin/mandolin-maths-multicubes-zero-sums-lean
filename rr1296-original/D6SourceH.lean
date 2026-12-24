import D6SourceNor
import D6SourceAtomRead
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualKxLane
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def cubKx (a b c:Int):SourceKx I A:=⟨fun j=>.plain (![a,b,c,0,0,0] j:A),.plain 0⟩
def cubPair (a b c:Int):Pair K:=⟨fun j=>(![a,b,c,0,0,0] j:K),0⟩
lemma cubKx_read (φ:A→+*K)(d:I→A)(a b c:Int):
 (cubKx (I:=I) a b c).read φ d=cubPair a b c:=by
 simp [cubKx,cubPair,SourceKx.read,SourceKx.port,PhysicalKx.read,Function.comp_def,toPort,value_const,map_intCast]
lemma cubPair_scalar (a:Int):cubPair (K:=K) a 0 0=scalarPair (a:K):=by
 unfold cubPair scalarPair
 congr 1
 funext j
 fin_cases j <;> simp
def sourceH8 :List AT:=[.kx (cubKx 0 0 8),.kx (cubKx (-8) (-8) (-4)),.kx (cubKx 8 4 2),.kx (cubKx 0 (-2) (-2)),.kx (cubKx 1 0 0)]
def sourceH9 :List AT:=[.kx (cubKx (-2) 0 0),.kx (cubKx 1 0 0)]
def sourceH0 (d:I→A)(u i q eu ei:C0):List AT:=
 let m:=atomPolyMul d u i q eu ei
 m (m (m [.kx (cubKx 1 0 0)] sourceH8) sourceH9) sourceH9
def pairH8 :List (Pair K):=[cubPair 0 0 8,cubPair (-8) (-8) (-4),cubPair 8 4 2,cubPair 0 (-2) (-2),scalarPair 1]
def pairH9 :List (Pair K):=[scalarPair (-2),scalarPair 1]
def pairH0 (u i q eu ei:K):List (Pair K):=
 let m:=pairPolyMul u i q eu ei
 m (m (m [scalarPair 1] pairH8) pairH9) pairH9
theorem sourceH0_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:C0):
 let V:=D6FormalActualPorts.value φ d
 (sourceH0 d u i q eu ei).map (SourceAtom.read φ d)=pairH0 (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)):=by
 simp only [sourceH0,pairH0,atomPolyMul_read φ d hd,sourceH8,sourceH9,List.map_cons,List.map_nil,SourceAtom.read,cubKx_read,cubPair_scalar,Int.cast_one,Int.cast_neg,Int.cast_ofNat,pairH8,pairH9]
#print axioms sourceH0_read
end AtlasD6SourceCell