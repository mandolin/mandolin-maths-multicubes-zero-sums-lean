import D6CleanPairBase
namespace AtlasD6PhysicalRelDown
open AtlasD6TowerRecursion
variable {S B:Type*}[CommRing S][CommRing B]
def relRead {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(P:D6Tag1DnormActual.JState S k):Prop :=
 D6ActualJbase.relation (stateRead h P)
theorem relDown {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(P:D6Tag1DnormActual.JState S (k+1))
 (H:relRead (extendTape h) P):relRead h (D6Tag1DnormActual.jDown d k P) := by
 unfold relRead at *
 rw [read_jDown]
 exact D6ActualJbase.reduce_relation _ H
theorem relDownFour (d:Nat→S)(f:S→+*B)(P:D6Tag1DnormActual.JState S 4)
 (H:relRead (packFour d f) P):relRead (baseTape d f) (D6Tag1DnormActual.jIter d 4 P) := by
 let h0:=baseTape d f
 let h1:=extendTape h0
 let h2:=extendTape h1
 let h3:=extendTape h2
 let P3:=D6Tag1DnormActual.jDown d 3 P
 let P2:=D6Tag1DnormActual.jDown d 2 P3
 let P1:=D6Tag1DnormActual.jDown d 1 P2
 exact relDown h0 P1 (relDown h1 P2 (relDown h2 P3 (relDown h3 P H)))
#print axioms relDown
#print axioms relDownFour
end AtlasD6PhysicalRelDown
