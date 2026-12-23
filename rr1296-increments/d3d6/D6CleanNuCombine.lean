import D6CleanNuEnd
namespace AtlasD6NuCombine
open AtlasD6TowerRecursion AtlasD6CubicFirst AtlasD6NuEnd AtlasD6NuTower D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
noncomputable def four_read_down (d:Nat→S)(f:S→+*B)(U X:Fin 16→S)(c:S) := by
 let h0:=baseTape d f
 let h1:=extendTape h0
 let h2:=extendTape h1
 let h3:=extendTape h2
 let U3:=normW d 3 (lower 3 U) (upper 3 U)
 let U2:=normW d 2 (lower 2 U3) (upper 2 U3)
 let U1:=normW d 1 (lower 1 U2) (upper 1 U2)
 let Y3:=lowAfterAdj ((extendTape h3).read U) ((extendTape h3).read X)
 let Y2:=lowAfterAdj (h3.read U3) Y3
 let Y1:=lowAfterAdj (h2.read U2) Y2
 have A:=readL_mul_down h3 U X c
 have B:=readL_down_any h2 U3 Y3 c
 have C:=readL_down_any h1 U2 Y2 c
 have D:=readL_down_any h0 U1 Y1 c
 exact (congrArg (fun z=>z.re.re.re) A).trans ((congrArg (fun z=>z.re.re) B).trans ((congrArg (fun z=>z.re) C).trans D))
open AtlasSixBridge AtlasEmbed AtlasD6NuRead AtlasD6NuBottom AtlasD6BaseNorm
lemma base_coeff (w:W):
 (cubDecode (fBase w).re).c0=decode w 0 := by
 rw [←enc_decode w,fBase_enc,cubDecode_encode,AtlasD6RingMap.decode_enc]
 rfl
noncomputable def Cphysical (v:Fin 137→ℤ) : Fin 16→W :=
 enc (AtlasSix.barOf (actualN (embed v))) • actualRelativeL (embed v)
noncomputable def physicalNu_read (v:Fin 137→ℤ)(X:Fin 16→W) := by
 let d:Nat→W:=(normInputs (embed v)).2.1
 let U:Fin 16→W:=fun j=>enc ((AtlasRaw137.exactStart (embed v)).U j)
 let c:=enc (AtlasSix.barOf (actualN (embed v)))
 let P:=mulAt d 4 (c • actualL d 4 U) X
 have A:=nu_read v (Cphysical v) X
 have B:=congrArg (fun z=> (cubDecode z.re).c0) (zero_read_four d fBase P)
 have D:=congrArg (fun z=> (cubDecode z.re).c0) (four_read_down d fBase U X c)
 exact A.trans ((base_coeff (P 0)).symm.trans (B.symm.trans D))
#print axioms base_coeff
#print axioms four_read_down
#print axioms physicalNu_read
end AtlasD6NuCombine


