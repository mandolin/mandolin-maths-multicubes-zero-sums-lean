import D6CleanNuLinear
namespace AtlasD6SixPhysicalRelations
open AtlasD6PhysicalTau AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6TowerRecursion AtlasD6PhysicalRelDown AtlasD6PackedRead AtlasD6NeutralNorm D6Tag1DnormActual
variable {S B:Type*}[CommRing S][CommRing B]
theorem six_rel {d:Nat→S}{f:S→+*B}(h:TapeHom d 4 f)(hu:h.read (unity 4)=1)
 (j:Fin 4)(U W V V2 V3 E1 E2:Fin 16→S)
 (H1:h.read V*h.read V-h.read W*h.read V2=h.read U*h.read E1)
 (H2:h.read V*h.read V2-h.read W*h.read V3=h.read U*h.read E2):
 let t:=tauTape d j
 let s:=fun X:Fin 16→S=>d j.val • X
 let R:=fun X Y Z V E=>relRead h (⟨U,E,X,Y,Z,V⟩:JState S 4)
 R (t V) (t V) V (s V) 0 ∧
 R (t V) (t W) V (s W) 0 ∧
 R (t W) (t W) W (s W) 0 ∧
 R V (t V) W (t V2) (t E1) ∧
 R V (t V2) W (t V3) (t E2) ∧
 R V (t W) W (t V) 0 := by
 dsimp only
 let t:=h.read (rootTape j)
 have ht : t*t=f (d j.val):=read_root_square h hu j
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · apply rel_intro h
   simp only [read_tau,h.read_smul,read_zero,mul_zero]
   linear_combination (h.read V*h.read V)*ht
 · apply rel_intro h
   simp only [read_tau,h.read_smul,read_zero,mul_zero]
   linear_combination (h.read V*h.read W)*ht
 · apply rel_intro h
   simp only [read_tau,h.read_smul,read_zero,mul_zero]
   linear_combination (h.read W*h.read W)*ht
 · apply rel_intro h
   simp only [read_tau]
   exact by linear_combination t*H1
 · apply rel_intro h
   simp only [read_tau]
   exact by linear_combination t*H2
 · apply rel_intro h
   simp only [read_tau,read_zero,mul_zero]
   ring
#print axioms six_rel
end AtlasD6SixPhysicalRelations