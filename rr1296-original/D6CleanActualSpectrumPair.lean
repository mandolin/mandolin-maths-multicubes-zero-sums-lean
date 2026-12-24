import D6CleanPairComplete
import D6CleanPackedSpectral
namespace AtlasD6ActualSpectrumPair
open AtlasD6PhysicalPairLaw AtlasD6PackedSpectral AtlasD6PhysicalProduction AtlasD6PhysicalRead AtlasD6PhysicalAux AtlasD6TowerRecursion AtlasSixBridge AtlasEmbed AtlasRaw137
noncomputable def T (v:Fin 137→ℤ)(n:Nat)(co:Fin (n+1)→ℚ):Fin 16→W :=
 fun i=>enc (weightedTape (srcDs (embed v) (exactStart (embed v)).r) (rawK v) (exactStart (embed v)).c n co i)
noncomputable def w0 (v:Fin 137→ℤ):Fin 16→W := T v 80 (AtlasCofSpectral.srcW (embed v) (exactStart (embed v)).r 0)
noncomputable def w1 (v:Fin 137→ℤ)(j:Fin 4):Fin 16→W := T v 80 (AtlasCofSpectral.srcW (embed v) (exactStart (embed v)).r j.succ)
noncomputable def w2 (v:Fin 137→ℤ)(j:Fin 4):Fin 16→W := T v 80 (V2Array (embed v) (exactStart (embed v)).r j)
noncomputable def w3 (v:Fin 137→ℤ)(j:Fin 4):Fin 16→W := T v 80 (V3Array (embed v) (exactStart (embed v)).r j)
noncomputable def e1 (v:Fin 137→ℤ)(j:Fin 4):Fin 16→W := T v 79 (S1Array (embed v) (exactStart (embed v)).r j)
noncomputable def e2 (v:Fin 137→ℤ)(j:Fin 4):Fin 16→W := T v 79 (S2Array (embed v) (exactStart (embed v)).r j)
theorem Ueq (v:Fin 137→ℤ): Uphys v = T v 81 (srcE (embed v) (exactStart (embed v)).r) := by
 funext i
 exact congrArg enc (rawU_exact v i)
theorem rel_intro {S B:Type*}[CommRing S][CommRing B] {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)
 (U X Y Z V E:Fin (2^k)→S)
 (H:h.read X*h.read Y-h.read Z*h.read V=h.read U*h.read E):
 AtlasD6PhysicalRelDown.relRead h (⟨U,E,X,Y,Z,V⟩:D6Tag1DnormActual.JState S k) := H
noncomputable def gen1 {B:Type*}[CommRing B](v:Fin 137→ℤ)(j:Fin 4)(f:W→+*B)(h:TapeHom (normInputs (embed v)).2.1 4 f)
 (hu:h.read (AtlasD6NeutralNorm.unity 4)=1) := by
 have H: h.read (w1 v j)*h.read (w1 v j)-h.read (w0 v)*h.read (w2 v j)=h.read (T v 81 (srcE (embed v) (exactStart (embed v)).r))*h.read (e1 v j) :=
  (read_spectrum (embed v) (rawK v) (exactStart (embed v)).c j f h hu).1
 have H':h.read (w1 v j)*h.read (w1 v j)-h.read (w0 v)*h.read (w2 v j)=h.read (Uphys v)*h.read (e1 v j) :=
  H.trans (congrArg (fun u=>h.read u*h.read (e1 v j)) (Ueq v).symm)
 exact rel_intro h (Uphys v) (w1 v j) (w1 v j) (w0 v) (w2 v j) (e1 v j) H'
noncomputable def gen2 {B:Type*}[CommRing B](v:Fin 137→ℤ)(j:Fin 4)(f:W→+*B)(h:TapeHom (normInputs (embed v)).2.1 4 f)
 (hu:h.read (AtlasD6NeutralNorm.unity 4)=1) := by
 have H: h.read (w1 v j)*h.read (w2 v j)-h.read (w0 v)*h.read (w3 v j)=h.read (T v 81 (srcE (embed v) (exactStart (embed v)).r))*h.read (e2 v j) :=
  (read_spectrum (embed v) (rawK v) (exactStart (embed v)).c j f h hu).2.1
 have H':h.read (w1 v j)*h.read (w2 v j)-h.read (w0 v)*h.read (w3 v j)=h.read (Uphys v)*h.read (e2 v j) :=
  H.trans (congrArg (fun u=>h.read u*h.read (e2 v j)) (Ueq v).symm)
 exact rel_intro h (Uphys v) (w1 v j) (w2 v j) (w0 v) (w3 v j) (e2 v j) H'
noncomputable def actualSpectrum1 (v:Fin 137→ℤ)(j:Fin 4) :=
 gen1 v j _ (packFour (normInputs (embed v)).2.1 AtlasD6CubicFirst.fBase) (AtlasD6PackedRead.unit_four (normInputs (embed v)).2.1 AtlasD6CubicFirst.fBase)
noncomputable def actualSpectrum2 (v:Fin 137→ℤ)(j:Fin 4) :=
 gen2 v j _ (packFour (normInputs (embed v)).2.1 AtlasD6CubicFirst.fBase) (AtlasD6PackedRead.unit_four (normInputs (embed v)).2.1 AtlasD6CubicFirst.fBase)
#print axioms Ueq
#print axioms actualSpectrum1
#print axioms actualSpectrum2
end AtlasD6ActualSpectrumPair