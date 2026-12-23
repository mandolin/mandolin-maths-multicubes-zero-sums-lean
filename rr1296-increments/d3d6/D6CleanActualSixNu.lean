import D6CleanActualSix
namespace AtlasD6ActualSixNu
open AtlasD6ActualSix AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6PhysicalTau AtlasD6PairComplete AtlasSixBridge AtlasEmbed AtlasRaw137 D6Tag1DnormActual
noncomputable def tt (v:Fin 137→ℤ)(j:Fin 4)(X:Fin 16→W):Fin 16→W:=tauTape (normInputs (embed v)).2.1 j X
noncomputable def ss (v:Fin 137→ℤ)(j:Fin 4)(X:Fin 16→W):Fin 16→W:=(normInputs (embed v)).2.1 j.val • X
noncomputable def law1 (v:Fin 137→ℤ)(j:Fin 4) :=
 actualPairLaw v (tt v j (w1 v j)) (tt v j (w1 v j)) (w1 v j) (ss v j (w1 v j)) 0 (actualSix v j).1
noncomputable def law2 (v:Fin 137→ℤ)(j:Fin 4) :=
 actualPairLaw v (tt v j (w1 v j)) (tt v j (w0 v)) (w1 v j) (ss v j (w0 v)) 0 (actualSix v j).2.1
noncomputable def law3 (v:Fin 137→ℤ)(j:Fin 4) :=
 actualPairLaw v (tt v j (w0 v)) (tt v j (w0 v)) (w0 v) (ss v j (w0 v)) 0 (actualSix v j).2.2.1
noncomputable def law4 (v:Fin 137→ℤ)(j:Fin 4) :=
 actualPairLaw v (w1 v j) (tt v j (w1 v j)) (w0 v) (tt v j (w2 v j)) (tt v j (e1 v j)) (actualSix v j).2.2.2.1
noncomputable def law5 (v:Fin 137→ℤ)(j:Fin 4) :=
 actualPairLaw v (w1 v j) (tt v j (w2 v j)) (w0 v) (tt v j (w3 v j)) (tt v j (e2 v j)) (actualSix v j).2.2.2.2.1
noncomputable def law6 (v:Fin 137→ℤ)(j:Fin 4) :=
 actualPairLaw v (w1 v j) (tt v j (w0 v)) (w0 v) (tt v j (w1 v j)) 0 (actualSix v j).2.2.2.2.2
#print axioms law1
#print axioms law2
#print axioms law3
#print axioms law4
#print axioms law5
#print axioms law6
end AtlasD6ActualSixNu