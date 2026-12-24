import D6CleanActualIntegerAux
namespace AtlasD6ActualIntegerTau
open AtlasD6ActualIntegerStartup AtlasD6ActualIntegerAux AtlasD6ActualIntegerNu AtlasD6ActualSixNu AtlasD6PhysicalTau AtlasSixBridge AtlasEmbed AtlasRaw137 AtlasIntegralBasis AtlasMaskTensor D6Tag1DnormActual D6ActualJbase
def rootC (j:Fin 4)(i:Fin 16):ℤ:=if i=mark j then 2 else if i=0 then -1 else 0
lemma rootC_check (j:Fin 4)(i:Fin 16):
 ∑ k:Fin 16, BN k i*(rootC j k:ℚ)= (if i=mark j then 1 else 0) := by revert j i; decide +kernel
lemma cRoot (j:Fin 4):Centered (rootTape (S:=W) j):=by
 refine ⟨fun i=>scalar (rootC j i:ℚ),fun i=>scalar_mem _,?_⟩
 funext i
 change (if i=mark j then 1 else 0)=centerEmbed (scalarHom (1/2:ℚ)) 4 (fun k=>scalarHom (rootC j k:ℚ)) i
 rw [center_array16 scalarHom]
 simp_rw [←map_mul,←map_sum]
 rw [rootC_check]
 split_ifs <;> simp
lemma cMul (v:Fin 137→ℤ)(X Y:Fin 16→W)(hx:Centered X)(hy:Centered Y):
 Centered (mulAt (normInputs (embed v)).2.1 4 X Y):=by
 obtain ⟨a,ha,hX⟩:=hx
 obtain ⟨b,hb,hY⟩:=hy
 have hh:2*(scalar (1/2:ℚ):W)=1:=by
  change 2*scalarHom (1/2:ℚ)=1
  rw [←map_ofNat scalarHom 2,←map_mul,show (2*(1/2):ℚ)=1 by norm_num,map_one]
 let σ:=physSigma v
 let σ':Nat→W:=fun i=>if i<4 then σ i else 0
 have hs:∀ i,σ' i∈intOrder:=by intro i;unfold σ';split_ifs with h;exact physSigma_mem v i h;exact intOrder.zero_mem
 refine ⟨centerMul σ 4 a b,?_,?_⟩
 · intro j
   rw [centerMul_congr σ σ' 4 (fun i hi=>by simp [σ',hi])]
   exact centerMul_mem intOrder σ' hs 4 a b ha hb j
 · rw [physSigma_eq,hX,hY,mul_transport _ hh]
lemma ctt (v:Fin 137→ℤ)(j:Fin 4)(X:Fin 16→W)(h:Centered X):Centered (tt v j X):=
 cMul v _ _ (cRoot j) h
lemma css (v:Fin 137→ℤ)(j:Fin 4)(X:Fin 16→W)(h:Centered X):Centered (ss v j X):=by
 unfold ss
 rw [physSigma_eq]
 have h4:(4:W)∈intOrder:=by
  have H:scalarHom (4:ℚ)=(4:W):=map_natCast scalarHom 4
  rw [←H]
  exact scalar_mem (4:ℤ)
 exact cScale _ (intOrder.add_mem (intOrder.mul_mem h4 (physSigma_mem v j.val j.isLt)) intOrder.one_mem) X h
#print axioms ctt
#print axioms css
end AtlasD6ActualIntegerTau
