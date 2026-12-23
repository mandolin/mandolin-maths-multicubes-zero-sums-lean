import D6CleanSixPhysicalRelations
namespace AtlasD6ActualSix
open AtlasD6PhysicalTau AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6TowerRecursion AtlasD6PackedSpectral AtlasSixBridge AtlasEmbed AtlasD6CubicFirst AtlasD6PackedRead AtlasD6NeutralNorm AtlasD6SixPhysicalRelations AtlasD6PhysicalRelDown D6Tag1DnormActual AtlasD6PhysicalProduction AtlasRaw137
noncomputable def actualSixGen {B:Type*}[CommRing B](v:Fin 137→ℤ)(j:Fin 4)(f:W→+*B)(h:TapeHom (normInputs (embed v)).2.1 4 f)(hu:h.read (unity 4)=1) := by
 have H1 : h.read (w1 v j)*h.read (w1 v j)-h.read (w0 v)*h.read (w2 v j)=h.read (Uphys v)*h.read (e1 v j) := gen1 v j f h hu
 have H2 : h.read (w1 v j)*h.read (w2 v j)-h.read (w0 v)*h.read (w3 v j)=h.read (Uphys v)*h.read (e2 v j) := gen2 v j f h hu
 exact six_rel h hu j (Uphys v) (w0 v) (w1 v j) (w2 v j) (w3 v j) (e1 v j) (e2 v j) H1 H2
noncomputable def actualSix (v:Fin 137→ℤ)(j:Fin 4) :=
 actualSixGen v j _ (packFour (normInputs (embed v)).2.1 fBase) (unit_four (normInputs (embed v)).2.1 fBase)
#print axioms actualSix
end AtlasD6ActualSix