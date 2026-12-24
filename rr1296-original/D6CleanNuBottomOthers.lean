import D6CleanNuBottomPhysical
namespace AtlasD6NuBottomPhysical
open AtlasD6PhysicalPairLaw AtlasD6TowerRecursion AtlasD6NuFinish AtlasD6CubicFirst AtlasSixBridge AtlasEmbed D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
lemma read_step_Y {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(P:D6Tag1DnormActual.JState S (k+1)):
 h.read (D6Tag1DnormActual.jDown d k P).Y =
 lowAfterAdj ((extendTape h).read P.U) ((extendTape h).read P.Y) := by
 exact congrArg JState.Y (read_jDown h P)
noncomputable def actualNuBottomY (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W) := by
 let d:Nat→W:=(normInputs (embed v)).2.1
 let P:=Jphys v X Y Z V E
 let P3:=D6Tag1DnormActual.jDown d 3 P
 let P2:=D6Tag1DnormActual.jDown d 2 P3
 let P1:=D6Tag1DnormActual.jDown d 1 P2
 let P0:=D6Tag1DnormActual.jDown d 0 P1
 let h0:=baseTape d fBase
 let h1:=extendTape h0
 let h2:=extendTape h1
 let h3:=extendTape h2
 let h4:=extendTape h3
 have H3:=read_step_Y h3 P
 have H2:=(read_step_Y h2 P3).trans (congrArg (lowAfterAdj (h3.read P3.U)) H3)
 have H1:=(read_step_Y h1 P2).trans (congrArg (lowAfterAdj (h2.read P2.U)) H2)
 have H0:=(read_step_Y h0 P1).trans (congrArg (lowAfterAdj (h1.read P1.U)) H1)
 have hn:=congrArg fBase (actualBottomU v X Y Z V E)
 have H:=actualNu_cubic v Y
 have hx:=congrArg (fun y:Base=>cNu (cubDecode (normU (fBase (enc (actualN (embed v)))))) (cubDecode (lowAfterAdj (fBase (enc (actualN (embed v)))) y))) H0.symm
 have hu:=congrArg (fun n:Base=>cNu (cubDecode (normU n)) (cubDecode (lowAfterAdj n (h0.read P0.Y)))) hn.symm
 exact H.trans (hx.trans hu)

lemma read_step_Z {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(P:D6Tag1DnormActual.JState S (k+1)):
 h.read (D6Tag1DnormActual.jDown d k P).Z =
 lowAfterAdj ((extendTape h).read P.U) ((extendTape h).read P.Z) := by
 exact congrArg JState.Z (read_jDown h P)
noncomputable def actualNuBottomZ (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W) := by
 let d:Nat→W:=(normInputs (embed v)).2.1
 let P:=Jphys v X Y Z V E
 let P3:=D6Tag1DnormActual.jDown d 3 P
 let P2:=D6Tag1DnormActual.jDown d 2 P3
 let P1:=D6Tag1DnormActual.jDown d 1 P2
 let P0:=D6Tag1DnormActual.jDown d 0 P1
 let h0:=baseTape d fBase
 let h1:=extendTape h0
 let h2:=extendTape h1
 let h3:=extendTape h2
 let h4:=extendTape h3
 have H3:=read_step_Z h3 P
 have H2:=(read_step_Z h2 P3).trans (congrArg (lowAfterAdj (h3.read P3.U)) H3)
 have H1:=(read_step_Z h1 P2).trans (congrArg (lowAfterAdj (h2.read P2.U)) H2)
 have H0:=(read_step_Z h0 P1).trans (congrArg (lowAfterAdj (h1.read P1.U)) H1)
 have hn:=congrArg fBase (actualBottomU v X Y Z V E)
 have H:=actualNu_cubic v Z
 have hx:=congrArg (fun y:Base=>cNu (cubDecode (normU (fBase (enc (actualN (embed v)))))) (cubDecode (lowAfterAdj (fBase (enc (actualN (embed v)))) y))) H0.symm
 have hu:=congrArg (fun n:Base=>cNu (cubDecode (normU n)) (cubDecode (lowAfterAdj n (h0.read P0.Z)))) hn.symm
 exact H.trans (hx.trans hu)

lemma read_step_W {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(P:D6Tag1DnormActual.JState S (k+1)):
 h.read (D6Tag1DnormActual.jDown d k P).W =
 lowAfterAdj ((extendTape h).read P.U) ((extendTape h).read P.W) := by
 exact congrArg JState.W (read_jDown h P)
noncomputable def actualNuBottomW (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W) := by
 let d:Nat→W:=(normInputs (embed v)).2.1
 let P:=Jphys v X Y Z V E
 let P3:=D6Tag1DnormActual.jDown d 3 P
 let P2:=D6Tag1DnormActual.jDown d 2 P3
 let P1:=D6Tag1DnormActual.jDown d 1 P2
 let P0:=D6Tag1DnormActual.jDown d 0 P1
 let h0:=baseTape d fBase
 let h1:=extendTape h0
 let h2:=extendTape h1
 let h3:=extendTape h2
 let h4:=extendTape h3
 have H3:=read_step_W h3 P
 have H2:=(read_step_W h2 P3).trans (congrArg (lowAfterAdj (h3.read P3.U)) H3)
 have H1:=(read_step_W h1 P2).trans (congrArg (lowAfterAdj (h2.read P2.U)) H2)
 have H0:=(read_step_W h0 P1).trans (congrArg (lowAfterAdj (h1.read P1.U)) H1)
 have hn:=congrArg fBase (actualBottomU v X Y Z V E)
 have H:=actualNu_cubic v V
 have hx:=congrArg (fun y:Base=>cNu (cubDecode (normU (fBase (enc (actualN (embed v)))))) (cubDecode (lowAfterAdj (fBase (enc (actualN (embed v)))) y))) H0.symm
 have hu:=congrArg (fun n:Base=>cNu (cubDecode (normU n)) (cubDecode (lowAfterAdj n (h0.read P0.W)))) hn.symm
 exact H.trans (hx.trans hu)

#print axioms actualNuBottomY
#print axioms actualNuBottomZ
#print axioms actualNuBottomW
end AtlasD6NuBottomPhysical
