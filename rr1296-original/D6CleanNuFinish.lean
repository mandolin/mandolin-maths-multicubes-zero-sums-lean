import D6CleanNuCombine
namespace AtlasD6NuFinish
open AtlasD6NuCombine AtlasD6NuRead AtlasD6NuEnd AtlasD6NuBottom AtlasD6TowerRecursion AtlasD6CubicFirst AtlasD6PhysicalN AtlasSixBridge AtlasEmbed D6Tag1DnormActual D6ActualJbase
lemma bottom_L_one (d:Nat→W)(U:Fin 1→W): (baseTape d fBase).read (actualL d 0 U)=1 := by
 simp [actualL,baseTape]
noncomputable def actualNu_cubic (v:Fin 137→ℤ)(X:Fin 16→W) := by
 let d:Nat→W:=(normInputs (embed v)).2.1
 let U:Fin 16→W:=fun j=>enc ((AtlasRaw137.exactStart (embed v)).U j)
 let h0:=baseTape d fBase
 let h1:=extendTape h0
 let h2:=extendTape h1
 let h3:=extendTape h2
 let U3:=normW d 3 (lower 3 U) (upper 3 U)
 let U2:=normW d 2 (lower 2 U3) (upper 2 U3)
 let U1:=normW d 1 (lower 1 U2) (upper 1 U2)
 let U0:=normW d 0 (lower 0 U1) (upper 0 U1)
 let Y3:=lowAfterAdj ((extendTape h3).read U) ((extendTape h3).read X)
 let Y2:=lowAfterAdj (h3.read U3) Y3
 let Y1:=lowAfterAdj (h2.read U2) Y2
 let Y0:=lowAfterAdj (h1.read U1) Y1
 let n:=actualN (embed v)
 let c:=enc (AtlasSix.barOf n)
 have H:=physicalNu_read v X
 have I: (cubDecode ((fBase c * h0.read (actualL d 0 U0)*Y0).re)).c0=
    (cubDecode ((fBase c * Y0).re)).c0 := by
    rw [show h0.read (actualL d 0 U0)=1 from bottom_L_one d U0,mul_one]
 exact H.trans (I.trans (cubic_read_coeff n Y0))
#print axioms bottom_L_one
#print axioms actualNu_cubic
end AtlasD6NuFinish
