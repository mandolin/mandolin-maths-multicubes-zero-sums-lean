import D6CleanActualIntegerSpectral
import D6AtlasJbaseAssembly
namespace AtlasD6ActualIntegerNu
open Matrix
open AtlasD6ActualIntegerSpectral AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6NuCombine AtlasD6NuRead AtlasSixBridge AtlasEmbed AtlasRaw137 AtlasIntegralBasis AtlasMaskTensor D6Tag1DnormActual D6ActualJbase
lemma W0_int (v:Fin 137→ℤ):
 ∃ a:TapeInt,w0 v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j)) := by
 unfold w0
 apply T_int
 rw [r_exact]
 exact AtlasCofSpectral.srcW_int _ _ _
lemma W1_int (v:Fin 137→ℤ)(j:Fin 4):
 ∃ a:TapeInt,w1 v j=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j)) := by
 unfold w1
 apply T_int
 rw [r_exact]
 exact AtlasCofSpectral.srcW_int _ _ _
lemma center_mul_scalar (c:W)(a:Fin 16→W):
 c • centerEmbed (scalar (1/2:ℚ)) 4 a =centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>c*a j):=by
 funext i
 change c*centerEmbed (scalarHom (1/2:ℚ)) 4 a i=centerEmbed (scalarHom (1/2:ℚ)) 4 (fun j=>c*a j) i
 rw [center_array16 scalarHom,center_array16 scalarHom,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 ring
lemma C_center (v:Fin 137→ℤ):
 ∃ a:Fin 16→W,(∀j,a j∈intOrder) ∧ Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 a := by
 obtain ⟨n,hn⟩:=actualN_int v
 obtain ⟨l,hl⟩:=actualRelativeL_int v
 let c:=enc (AtlasSix.barOf (actualN (embed v)))
 have hc:c∈intOrder:=by
  unfold c
  rw [hn]
  change enc (AtlasSix.barOf (old (fun i=>(n i:ℚ)))) ∈ intOrder
  rw [bar_integral]
  exact ⟨(newMat n).adjugate *ᵥ AtlasSix.one6,rfl⟩
 refine ⟨fun j=>c*intEnc (l j),fun j=>intOrder.mul_mem hc ⟨_,rfl⟩,?_⟩
 unfold Cphysical
 rw [hl]
 exact center_mul_scalar c _
lemma old0_int (x:Fin 6→ℤ):∃ z:ℤ,old (castVec x) 0=(z:ℚ):=by
 refine ⟨x 0-x 3,?_⟩
 simp [old,AtlasIntegralBasis.k2,castVec]
lemma decode0_int (x:W)(hx:x∈intOrder):∃ z:ℤ,decode x 0=(z:ℚ):=by
 obtain ⟨a,ha⟩:=hx
 rw [←ha]
 unfold intEnc
 rw [AtlasD6RingMap.decode_enc]
 exact old0_int a
lemma Nu_center_int (v:Fin 137→ℤ)(a:Fin 16→W)(ha:∀j,a j∈intOrder):
 ∃ z:ℤ,16*Nu v (centerEmbed (scalar (1/2:ℚ)) 4 a)=(z:ℚ):=by
 obtain ⟨c,hc,hC⟩:=C_center v
 unfold Nu
 rw [nu_read,hC]
 let X:=mulAt (normInputs (embed v)).2.1 4 (centerEmbed (scalar (1/2:ℚ)) 4 c) (centerEmbed (scalar (1/2:ℚ)) 4 a) 0
 obtain ⟨z,hz⟩:=decode0_int (16*X) (scaled_product_zero_mem v c a hc ha)
 refine ⟨z,?_⟩
 rw [←hz,decode_num16]
 rfl
#print axioms W0_int
#print axioms W1_int
#print axioms Nu_center_int
end AtlasD6ActualIntegerNu
