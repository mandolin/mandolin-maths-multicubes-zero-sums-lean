import D6GammaTag1Late
namespace AtlasD6GammaLink8
open AtlasD6GammaLinkActual AtlasD6GammaLinkFinal AtlasD6GammaLanes AtlasD6GammaJoint AtlasD6GammaActualFrontLane AtlasD6GammaSplitJSource AtlasD6GammaRawFirst
open Finset
variable {K:Type*}[CommRing K]
def a4 (ns:Fin 8→K):K:=ns 0*ns 1*ns 2*ns 3
def b4 (ns:Fin 8→K):K:=ns 4*ns 5*ns 6*ns 7
def prod8 (ns:Fin 8→K):K:=∏ i,ns i
lemma prod8_eq (ns:Fin 8→K):prod8 ns=a4 ns*b4 ns:=by simp [prod8,a4,b4,Fin.prod_univ_succ];ring
def tail8 (ns:Fin 8→K):K:=∏i,ns i^(3-i.val%4)
def M8 (ns:Fin 8→K):K:=∏i,ns i^(1+i.val%4)
def inputs (s H Z q:K)(ns:Fin 8→K)(p:Fin 19→K):Fin 7→K:=
 let A:=ca s H (2*Z) (a4 ns) (b4 ns) q
 let B:=cb s H (2*Z) (a4 ns) (b4 ns) q
 fun i=>pval A B (pairInputs A B (frontJ A s H (p 0) (p 1) (p 2) (p 3) (p 4)) (splitJ B s H (p 5) (p 6) (p 7)) (p 8) (p 9) (fun j=>p ⟨j.val+12,by omega⟩) i)
def raw9 (s H Z q:K)(ns:Fin 8→K)(p:Fin 19→K):Fin 9→K:=
 let z:=inputs s H Z q ns p
 ![p 10,z 0,z 1,z 2,z 3,z 4,z 5,z 6,p 11]
def output5 (s H Z q:K)(ns:Fin 8→K)(p:Fin 19→K):Fin 5→K:=
 actualFinal s H Z (a4 ns) (b4 ns) q (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) (tail8 ns) (fun i=>p ⟨i.val+12,by omega⟩)
def link8 (s H Z q:K)(ns:Fin 8→K)(p:Fin 19→K):K×(Fin 9→K)×(Fin 5→K):=
 (M8 ns,raw9 s H Z q ns p,output5 s H Z q ns p)
theorem gamma_link8_int (s H Z q:ℤ)(ns:Fin 8→ℤ)(p:Fin 19→ℤ)
 (hx:4*Z^3-s^6+H^6=q*prod8 ns):sumCube (link8 s H Z q ns p).2.2=0:=by
 unfold link8 output5
 apply gamma_link_int
 rw [prod8_eq] at hx
 exact hx
lemma concrete_one (N:ℤ):
 let ns:Fin 8→ℤ:=![1,1,1,1,1,1,1,N]
 a4 ns=1 ∧ b4 ns=N ∧ tail8 ns=1 ∧ M8 ns=N^4:=by
 dsimp only
 simp [a4,b4,tail8,M8,Fin.prod_univ_succ]
#print axioms gamma_link8_int
end AtlasD6GammaLink8