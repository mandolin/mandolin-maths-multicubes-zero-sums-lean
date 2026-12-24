import D6CleanNuFinish
namespace AtlasD6NuSameTower
open AtlasD6NuCombine AtlasD6NuFinish AtlasD6NuEnd AtlasD6TowerRecursion AtlasD6CubicFirst AtlasD6PhysicalN AtlasSixBridge AtlasEmbed D6Tag1DnormActual D6ActualJbase
noncomputable def actualNu_same_tower (v:Fin 137→ℤ)(X:Fin 16→W) := by
 let d:Nat→W:=(normInputs (embed v)).2.1
 let U:Fin 16→W:=fun j=>enc ((AtlasRaw137.exactStart (embed v)).U j)
 let h0:=baseTape d fBase
 let h1:=extendTape h0
 let h2:=extendTape h1
 let h3:=extendTape h2
 let h4:=extendTape h3
 let U3:=normW d 3 (lower 3 U) (upper 3 U)
 let U2:=normW d 2 (lower 2 U3) (upper 2 U3)
 let U1:=normW d 1 (lower 1 U2) (upper 1 U2)
 let Y3:=lowAfterAdj (h4.read U) (h4.read X)
 let Y2:=lowAfterAdj (h3.read U3) Y3
 let Y1:=lowAfterAdj (h2.read U2) Y2
 let Y0:=lowAfterAdj (h1.read U1) Y1
 let N3:=normU (h4.read U)
 let N2:=normU N3
 let N1:=normU N2
 let N0:=normU N1
 let Z2:=lowAfterAdj N3 Y3
 let Z1:=lowAfterAdj N2 Z2
 let Z0:=lowAfterAdj N1 Z1
 have hU3: h3.read U3=N3 := (extend_norm h3 U).symm
 have hU2: h2.read U2=N2 := (extend_norm h2 U3).symm.trans (congrArg normU hU3)
 have hU1: h1.read U1=N1 := (extend_norm h1 U2).symm.trans (congrArg normU hU2)
 have hY2:Y2=Z2:=congrArg (fun n=>lowAfterAdj n Y3) hU3
 have hY1:Y1=Z1:= (congrArg (fun n=>lowAfterAdj n Y2) hU2).trans (congrArg (lowAfterAdj N2) hY2)
 have hY0:Y0=Z0:= (congrArg (fun n=>lowAfterAdj n Y1) hU1).trans (congrArg (lowAfterAdj N1) hY1)
 have hN : N0=fBase (enc (actualN (embed v))) := actualN_tower (embed v) bc bu bi bu_cube bi_square
 have h := actualNu_cubic v X
 have hh := congrArg (fun n:Base=>cNu (cubDecode (normU n)) (cubDecode (lowAfterAdj n Y0))) hN.symm
 have hj := congrArg (fun y:Base=>cNu (cubDecode (normU N0)) (cubDecode (lowAfterAdj N0 y))) hY0
 exact h.trans (hh.trans hj)
#print axioms actualNu_same_tower
end AtlasD6NuSameTower
