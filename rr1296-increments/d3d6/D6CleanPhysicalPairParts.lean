import D6CleanPhysicalRelDown
namespace AtlasD6PhysicalPairLaw
open AtlasD6PackedPair AtlasD6QEnd AtlasD6NuSameTower AtlasD6NuRead AtlasD6NuCombine AtlasD6CubicFirst AtlasD6TowerRecursion AtlasSixBridge AtlasEmbed AtlasJbaseWrap D6ActualJbase
noncomputable def Uphys (v:Fin 137→ℤ):Fin 16→W := fun i=>enc ((AtlasRaw137.exactStart (embed v)).U i)
noncomputable def Rphys (v:Fin 137→ℤ):ℚ := (AtlasRaw137.exactStart (embed v)).r
noncomputable def qphys (v:Fin 137→ℤ):ℚ := AtlasSix.rOf (actualOut (embed v))
noncomputable def Jphys (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W):D6Tag1DnormActual.JState W 4 :=
 ⟨Uphys v,E,X,Y,Z,V⟩
noncomputable def Nu (v:Fin 137→ℤ)(X:Fin 16→W):ℚ := actualNu v (Cphysical v) X
noncomputable def Q (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W):ℚ :=
 Rphys v*actualJbase v (Jphys v X Y Z V E)
noncomputable def statePack (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W) :=
 stateRead (packFour (normInputs (embed v)).2.1 fBase) (Jphys v X Y Z V E)
def relationAt {B:Type*}[CommRing B](v:Fin 137→ℤ)(f:W→+*B)(h:TapeHom (normInputs (embed v)).2.1 4 f)(P:D6Tag1DnormActual.JState W 4):Prop :=
 relation (stateRead h P)
noncomputable def physicalRel (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W):Prop :=
 AtlasD6PhysicalRelDown.relRead (packFour (normInputs (embed v)).2.1 fBase) (Jphys v X Y Z V E)
noncomputable def actualRelBottom (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W)(rel:physicalRel v X Y Z V E) :=
 AtlasD6PhysicalRelDown.relDownFour (normInputs (embed v)).2.1 fBase (Jphys v X Y Z V E) rel
theorem actualBottomU (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W):
 (D6Tag1DnormActual.jIter (normInputs (embed v)).2.1 4 (Jphys v X Y Z V E)).U 0 = enc (actualN (embed v)) := by
 rw [actualN,enc_decode]
 rfl
noncomputable def actualNormBottom (v:Fin 137→ℤ)(X Y Z V E:Fin 16→W) := by
 let P0:=D6Tag1DnormActual.jIter (normInputs (embed v)).2.1 4 (Jphys v X Y Z V E)
 have hn:=congrArg (fun w:W=>cnorm (cubDecode (normU (fBase w)))) (actualBottomU v X Y Z V E)
 exact hn.trans ((base_norm (actualN (embed v))).trans (AtlasD6ActualNorm.actual_norm_N (embed v)))
#print axioms actualRelBottom
#print axioms actualBottomU
#print axioms actualNormBottom
end AtlasD6PhysicalPairLaw
