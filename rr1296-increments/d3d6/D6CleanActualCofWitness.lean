import D6CleanActualNuRec
import D6Tag1CofInputSameRaw
namespace AtlasD6ActualCofWitness
open AtlasD6ActualNuRec AtlasD6ActualRecurrence AtlasD6ActualSixNu AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6NuLinear AtlasD6NuRead AtlasSixBridge AtlasEmbed AtlasRaw137
open D6Tag1ActualUpperPorts GammaActualRawAST.Cof137
noncomputable def cofs (v:Fin 137→ℤ):CofInputScalars ℚ :=
 ⟨Rphys v,qphys v,fun j=>Nu v (tt v j (w1 v j)),fun j=>Nu v (tt v j (w0 v)),fun j=>Nu v (w1 v j),fun _=>Nu v (w0 v),
 fun j=>Nu v (tt v j (w2 v j)),fun j=>Nu v (tt v j (w3 v j)),
 fun j=> ![ Q v (tt v j (w1 v j)) (tt v j (w1 v j)) (w1 v j) (ss v j (w1 v j)) 0,
 Q v (tt v j (w1 v j)) (tt v j (w0 v)) (w1 v j) (ss v j (w0 v)) 0,
 Q v (tt v j (w0 v)) (tt v j (w0 v)) (w0 v) (ss v j (w0 v)) 0,
 Q v (w1 v j) (tt v j (w1 v j)) (w0 v) (tt v j (w2 v j)) (tt v j (e1 v j)),
 Q v (w1 v j) (tt v j (w2 v j)) (w0 v) (tt v j (w3 v j)) (tt v j (e2 v j)),
 Q v (w1 v j) (tt v j (w0 v)) (w0 v) (tt v j (w1 v j)) 0]⟩
noncomputable def delta (v:Fin 137→ℤ)(j:Fin 4):ℚ :=
 let b:=GammaActualRawAST.Cof137.readBlock (fun i=>(v i:ℚ)) j
 b.t^2+Rphys v*b.n
open GammaActualRawAST.IntegralTower137
lemma phase_row (j:Fin 4)(i:Fin 7):
 rowAt (phaseIndex j i) = (if i=0 then (-1,[(phaseIndex j i,2)]) else if i=1 then (0,[(phaseIndex j i,4)]) else (0,[(phaseIndex j i,1)])) := by
 revert j i
 decide +kernel
lemma block_entry (v:Fin 137→ℤ)(j:Fin 4)(i:Fin 7):
 (embed v (AtlasRaw137.blockIdx j i):ℚ)=inputEmbed (fun k=>(v k:ℚ)) (phaseIndex j i) := by
 change AtlasRaw137.readBlock (embed v) j i = _
 rw [AtlasEmbed.embed_block,inputEmbed,phase_row]
 have h:AtlasRaw137.blockIdx j i=phaseIndex j i:=by rfl
 simp only [AtlasEmbed.blockInt,h]
 split_ifs <;> simp [rowValue] <;> ring
lemma delta_eq (v:Fin 137→ℤ)(j:Fin 4):
 (normInputs (embed v)).2.1 j.val=scalar (delta v j) := by
 simp only [normInputs,rawT,rawN,delta,Rphys,GammaActualRawAST.Cof137.readBlock]
 have h0 : AtlasRaw137.readBlock (embed v) j 0 = inputEmbed (fun k=>(v k:ℚ)) (phaseIndex j 0) := block_entry v j 0
 have h1 : AtlasRaw137.readBlock (embed v) j 1 = inputEmbed (fun k=>(v k:ℚ)) (phaseIndex j 1) := block_entry v j 1
 simp only [dif_pos j.isLt]
 rw [h0,h1]
lemma ss_nu (v:Fin 137→ℤ)(j:Fin 4)(X:Fin 16→W):
 Nu v (ss v j X)=delta v j*Nu v X := by
 unfold ss Nu
 rw [delta_eq]
 exact nu_scale v _ X (delta v j)
lemma fact_eq (v:Fin 137→ℤ)(j:Fin 4):
 AtlasCofSpectral.rawF (embed v) (exactStart (embed v)).r j =
 valFactor (Rphys v) (factorK j) (GammaActualRawAST.Cof137.readBlock (fun i=>(v i:ℚ)) j) := by
 unfold AtlasCofSpectral.rawF AtlasCofSpectral.blockCast AtlasCofSpectral.blockOf GammaActualRawAST.Cof137.readBlock Rphys
 simp_rw [block_entry]
theorem actual_witness (v:Fin 137→ℤ)(j:Fin 4):CofRegularWitness (fun i=>(v i:ℚ)) (cofs v) j := by
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 · have h:=law1 v j
   change Nu v (tt v j (w1 v j))*Nu v (tt v j (w1 v j))-Nu v (w1 v j)*Nu v (ss v j (w1 v j))=_ at h
   rw [ss_nu] at h
   change Nu v (tt v j (w1 v j))^2-delta v j*Nu v (w1 v j)^2=qphys v * Q v (tt v j (w1 v j)) (tt v j (w1 v j)) (w1 v j) (ss v j (w1 v j)) 0
   rw [show _ - delta v j*Nu v (w1 v j)^2=Nu v (tt v j (w1 v j))*Nu v (tt v j (w1 v j))-Nu v (w1 v j)*(delta v j*Nu v (w1 v j)) by ring]
   exact h
 · have h:=law2 v j
   change Nu v (tt v j (w1 v j))*Nu v (tt v j (w0 v))-Nu v (w1 v j)*Nu v (ss v j (w0 v))=_ at h
   rw [ss_nu] at h
   change Nu v (tt v j (w1 v j))*Nu v (tt v j (w0 v))-delta v j*Nu v (w1 v j)*Nu v (w0 v)=qphys v * Q v (tt v j (w1 v j)) (tt v j (w0 v)) (w1 v j) (ss v j (w0 v)) 0
   rw [show _ - delta v j*Nu v (w1 v j)*Nu v (w0 v)=Nu v (tt v j (w1 v j))*Nu v (tt v j (w0 v))-Nu v (w1 v j)*(delta v j*Nu v (w0 v)) by ring]
   exact h
 · have h:=law3 v j
   change Nu v (tt v j (w0 v))*Nu v (tt v j (w0 v))-Nu v (w0 v)*Nu v (ss v j (w0 v))=_ at h
   rw [ss_nu] at h
   change Nu v (tt v j (w0 v))^2-delta v j*Nu v (w0 v)^2=qphys v*Q v (tt v j (w0 v)) (tt v j (w0 v)) (w0 v) (ss v j (w0 v)) 0
   rw [show _ - delta v j*Nu v (w0 v)^2=Nu v (tt v j (w0 v))*Nu v (tt v j (w0 v))-Nu v (w0 v)*(delta v j*Nu v (w0 v)) by ring]
   exact h
 · exact law4 v j
 · exact law5 v j
 · exact law6 v j
 · simpa only [cofs,fc,fB,fa,fact_eq,Rphys] using nu_rec v j
#print axioms actual_witness
end AtlasD6ActualCofWitness