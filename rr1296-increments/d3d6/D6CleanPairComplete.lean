import D6CleanNuBottomOthers
namespace AtlasD6PairComplete
open AtlasD6PhysicalPairLaw AtlasD6NuBottomPhysical AtlasD6PackedPair AtlasD6QEnd AtlasD6CubicFirst AtlasD6TowerRecursion AtlasSixBridge AtlasEmbed D6ActualJbase
noncomputable def actualPairLaw (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W)(rel:physicalRel v X Y Z V E) := by
 let d:Nat→W:=(normInputs (embed v)).2.1
 let P:=Jphys v X Y Z V E
 let P0:=D6Tag1DnormActual.jIter d 4 P
 let sb:=stateRead (baseTape d fBase) P0
 have hb:=actualRelBottom v X Y Z V E rel
 have hh:=reduce_relation sb hb
 have hn:=actualNormBottom v X Y Z V E
 have H:=reduced_Q_law (reduce sb) hh (Rphys v) (qphys v) hn
 have HX:=actualNuBottomX v X Y Z V E
 have HY:=actualNuBottomY v X Y Z V E
 have HZ:=actualNuBottomZ v X Y Z V E
 have HV:=actualNuBottomW v X Y Z V E
 have HQ:=congrArg (fun x=>Rphys v*x) (baseQEq d P0)
 exact (congrArg₂ (fun a b=>a-b) (congrArg₂ (·*·) HX HY) (congrArg₂ (·*·) HZ HV)).trans (H.trans (congrArg (fun a=>qphys v*a) HQ.symm))
#print axioms actualPairLaw
end AtlasD6PairComplete
